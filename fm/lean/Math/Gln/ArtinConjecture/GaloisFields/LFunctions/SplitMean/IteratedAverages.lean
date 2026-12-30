import Gln.ArtinConjecture.GaloisFields.LFunctions.LatticeAverages.PreservedProperties
set_option autoImplicit false
set_option linter.unusedSectionVars false
attribute [-instance] AutomorphicRepresentationsGL.matrixMeasurableSpace SymplecticTransfer.fvMeas
open MeasureTheory Matrix Filter ArtinGalois.EllipticWhittakerLocal
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.SplitWhittakerFold
open ArtinGaloisProofs.a5x_avg (nG box mu T box_compact nCol_cont nCol_mul nCol_zero ev_unit)

local instance bK (x : LocalCorrespondence.LF) : BorelSpace x.K := ⟨rfl⟩

structure AverageSequenceData (x : LocalCorrespondence.LF) (r : ℕ) where
  j : ℕ → ℕ
  hj : ∀ i, r ≤ j i
  l : ℕ → ℕ
  a : ℕ → (Fin r → x.K) → ℂ
  b : ℕ → (Fin r → x.K) → ℂ
  ca : ∀ i, Continuous (a i)
  cb : ∀ i, Continuous (b i)

variable {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n r : ℕ} (S : AverageSequenceData x r)

def IsRightInvariantNearOne (W : x.G n → x.G n → ℂ) : Prop := ∃ V ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) x.K),
  ∀ g₁ g₂ h₁ h₂ : x.G n, h₁.val ∈ V → h₂.val ∈ V → W (g₁ * h₁) (g₂ * h₂) = W g₁ g₂

def T1 (i : ℕ) (W : x.G n → ℂ) : x.G n → ℂ := T D n r (S.j i) (S.hj i) (S.l i) (S.a i) W
def T2 (i : ℕ) (W : x.G n → ℂ) : x.G n → ℂ := T D n r (S.j i) (S.hj i) (S.l i) (S.b i) W
def O1 (W : x.G n → x.G n → ℂ) (i : ℕ) : x.G n → x.G n → ℂ := fun g₁ g₂ => T1 D S i (fun p => W p g₂) g₁
def O2 (W : x.G n → x.G n → ℂ) (i : ℕ) : x.G n → x.G n → ℂ := fun g₁ g₂ => T2 D S i (W g₁) g₂

variable {D S}

theorem conj_ev {j : ℕ} (h : r ≤ j) (l : ℕ) {V : Set (Matrix (Fin n) (Fin n) x.K)} (hV : V ∈ 𝓝 1) :
    ∀ᶠ a in 𝓝 (1 : Matrix (Fin n) (Fin n) x.K), ∀ z ∈ box x r l,
      upperUnipotentColumn (x := x) n r j (-z) * a * upperUnipotentColumn n r j z ∈ V := by
  have hc : Continuous fun p : Matrix (Fin n) (Fin n) x.K × (Fin r → x.K) =>
      upperUnipotentColumn (x := x) n r j (-p.2) * p.1 * upperUnipotentColumn n r j p.2 :=
    ((((nCol_cont n r j).comp continuous_neg).comp continuous_snd).matrix_mul continuous_fst).matrix_mul
      ((nCol_cont n r j).comp continuous_snd)
  refine (box_compact l).eventually_forall_of_forall_eventually fun z _ => ?_
  refine hc.continuousAt.preimage_mem_nhds ?_
  simpa [nCol_mul n r j h, nCol_zero] using hV

theorem lv1 {W : x.G n → x.G n → ℂ} (H : IsRightInvariantNearOne W) (i : ℕ) : IsRightInvariantNearOne (O1 D S W i) := by
  obtain ⟨V, hV, hW⟩ := H
  refine ⟨_, inter_mem (conj_ev (S.hj i) (S.l i) hV) hV, fun g₁ g₂ h₁ h₂ k₁ k₂ => ?_⟩
  refine setIntegral_congr_fun (box_compact (S.l i)).measurableSet fun z hz => ?_
  have e : g₁ * h₁ * nG n r (S.j i) (S.hj i) z = g₁ * nG n r (S.j i) (S.hj i) z *
      ((nG n r (S.j i) (S.hj i) z)⁻¹ * h₁ * nG n r (S.j i) (S.hj i) z) := by group
  dsimp only
  rw [e, hW _ _ ((nG n r (S.j i) (S.hj i) z)⁻¹ * h₁ * nG n r (S.j i) (S.hj i) z) h₂ (k₁.1 z hz) k₂.2]

theorem lv2 {W : x.G n → x.G n → ℂ} (H : IsRightInvariantNearOne W) (i : ℕ) : IsRightInvariantNearOne (O2 D S W i) := by
  obtain ⟨V, hV, hW⟩ := H
  refine ⟨_, inter_mem (conj_ev (S.hj i) (S.l i) hV) hV, fun g₁ g₂ h₁ h₂ k₁ k₂ => ?_⟩
  refine setIntegral_congr_fun (box_compact (S.l i)).measurableSet fun z hz => ?_
  have e : g₂ * h₂ * nG n r (S.j i) (S.hj i) z = g₂ * nG n r (S.j i) (S.hj i) z *
      ((nG n r (S.j i) (S.hj i) z)⁻¹ * h₂ * nG n r (S.j i) (S.hj i) z) := by group
  rw [e, hW _ _ h₁ ((nG n r (S.j i) (S.hj i) z)⁻¹ * h₂ * nG n r (S.j i) (S.hj i) z) k₁.2 (k₂.1 z hz)]

theorem continuous_mul_columnUnipotent_pair {W : x.G n → x.G n → ℂ} (H : IsRightInvariantNearOne W) {c d : ℕ} (hc : r ≤ c) (hd : r ≤ d) (g₁ g₂ : x.G n) :
    Continuous fun z : (Fin r → x.K) × (Fin r → x.K) => W (g₁ * nG n r c hc z.1) (g₂ * nG n r d hd z.2) := by
  obtain ⟨V, hV, hW⟩ := H
  refine continuous_iff_continuousAt.2 fun p => ?_
  have e : ∀ (j : ℕ) (h : r ≤ j) (u v : Fin r → x.K), nG (x := x) n r j h u = nG n r j h v * nG n r j h (u - v) :=
    fun j h u v => Units.ext (by
      show upperUnipotentColumn n r j u = upperUnipotentColumn n r j v * upperUnipotentColumn n r j (u - v)
      rw [nCol_mul n r j h, add_sub_cancel])
  have k : ∀ (j : ℕ) (u : Fin r → x.K), ∀ᶠ v in 𝓝 u, upperUnipotentColumn (x := x) n r j (v - u) ∈ V := fun j u =>
    ((nCol_cont n r j).comp (continuous_id.sub continuous_const)).continuousAt.preimage_mem_nhds
      (by simpa [nCol_zero] using hV)
  refine (continuousAt_const (y := W (g₁ * nG n r c hc p.1) (g₂ * nG n r d hd p.2))).congr ?_
  filter_upwards [continuous_fst.continuousAt.eventually (k c p.1), continuous_snd.continuousAt.eventually (k d p.2)]
    with z h1 h2
  rw [e c hc z.1 p.1, e d hd z.2 p.2, ← mul_assoc, ← mul_assoc]
  exact (hW _ _ _ _ h1 h2).symm

theorem comm {W : x.G n → x.G n → ℂ} (H : IsRightInvariantNearOne W) (i k : ℕ) :
    O1 D S (O2 D S W k) i = O2 D S (O1 D S W i) k := by
  funext g₁ g₂
  have := D.haar
  simp only [O1, O2, T1, T2, T]
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap]
  · simp_rw [← mul_assoc, mul_comm (S.a i _) (S.b k _)]
  · rw [Measure.prod_restrict]
    refine ContinuousOn.integrableOn_compact ((box_compact _).prod (box_compact _)) (Continuous.continuousOn ?_)
    exact ((S.ca i).comp continuous_fst).mul (((S.cb k).comp continuous_snd).mul
      (continuous_mul_columnUnipotent_pair H (S.hj i) (S.hj k) g₁ g₂))

theorem comm1 (l : List ℕ) (i : ℕ) : ∀ {W : x.G n → x.G n → ℂ}, IsRightInvariantNearOne W →
    O2 D S (l.foldl (O1 D S) W) i = l.foldl (O1 D S) (O2 D S W i) := by
  induction l with
  | nil => intro W _; rfl
  | cons a l ih =>
    intro W H
    rw [List.foldl_cons, List.foldl_cons, ih (lv1 H a), comm H a i]

theorem level_foldl_fst (l : List ℕ) : ∀ {W : x.G n → x.G n → ℂ}, IsRightInvariantNearOne W → IsRightInvariantNearOne (l.foldl (O1 D S) W) := by
  induction l with
  | nil => exact fun H => H
  | cons a l ih => exact fun H => ih (lv1 H a)

theorem level_foldl_snd (l : List ℕ) : ∀ {W : x.G n → x.G n → ℂ}, IsRightInvariantNearOne W → IsRightInvariantNearOne (l.foldl (O2 D S) W) := by
  induction l with
  | nil => exact fun H => H
  | cons a l ih => exact fun H => ih (lv2 H a)

theorem both (l : List ℕ) {W : x.G n → x.G n → ℂ} (H : IsRightInvariantNearOne W) :
    l.foldl (fun W i => O1 D S (O2 D S W i) i) W = l.foldl (O1 D S) (l.foldl (O2 D S) W) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, comm1 l a (level_foldl_snd l H)]

theorem foldl_fst_apply (l : List ℕ) : ∀ (W : x.G n → x.G n → ℂ) (g₁ g₂ : x.G n),
    l.foldl (O1 D S) W g₁ g₂ = l.foldl (fun V i => T1 D S i V) (fun p => W p g₂) g₁ := by
  induction l with
  | nil => intros; rfl
  | cons a l ih => intro W g₁ g₂; rw [List.foldl_cons, ih]; rfl

theorem foldl_snd_apply (l : List ℕ) : ∀ (W : x.G n → x.G n → ℂ) (g₁ g₂ : x.G n),
    l.foldl (O2 D S) W g₁ g₂ = l.foldl (fun V i => T2 D S i V) (W g₁) g₂ := by
  induction l with
  | nil => intros; rfl
  | cons a l ih => intro W g₁ g₂; rw [List.foldl_cons, ih]; rfl

end ArtinGaloisProofs.SplitWhittakerFold
