import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalIndicatorMeasure
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalApproximationCongruence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.SplitVector.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (F : Model 𝔈 K)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E} (s : Bool)

variable {F} in
def pieceT (𝔉 : Vec.Frame N F) (j' : ℕ) (c : GL (Fin N) K) : Set (GL (Fin N) K × GL (Fin N) K) :=
  {k | (c⁻¹ * k.1, k.2) ∈ 𝔉.U j'}

def pairIndicator (U : Set (GL (Fin N) K × GL (Fin N) K)) : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K := U.indicator 1

variable (S) in
def trA (c : GL (Fin N) K) (X : Pole p (F.Idx N) → Pole p (F.Idx N) → E.𝔸 (NormalClosureIntegers K)) (α β : Pole p (F.Idx N)) : E.𝔸 (NormalClosureIntegers K) :=
  ↑(E.univ (NormalClosureIntegers K) (S.π (c⁻¹).det)) *
    Classical.epsilon fun y => HasAdicSumModPowers (fun α' => algebraMap (Z2 p) (NormalClosureIntegers K) (𝔈.mat (F.mulMat ↑c⁻¹ 1) α' α) • X α' β) y

theorem sep {x : E.𝔸 (NormalClosureIntegers K)} (h : ∀ e : ℕ, x ∈ E.𝕀 (NormalClosureIntegers K) ^ e) : x = 0 := by
  have hw : HasAdicSumModPowers (fun _ : Empty => (0 : E.𝔸 (NormalClosureIntegers K))) x := fun e j =>
    Filter.Eventually.of_forall fun s => ⟨0, by simpa using h e⟩
  have h0 : HasAdicSumModPowers (fun _ : Empty => (0 : E.𝔸 (NormalClosureIntegers K))) 0 := fun e j =>
    Filter.Eventually.of_forall fun s => ⟨0, by simp⟩
  exact HasAdicSumModPowers.unique hw h0

theorem pairMeasure_indicator_translate (𝔉 : Vec.Frame N F) : ∀ᶠ j' in atTop, ∀ (c : GL (Fin N) K) (α β : Pole p (F.Idx N)),
    PairMeasure F S true (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ pairIndicator (pieceT 𝔉 j' c)) α β =
      trA F S c (fun α β => PairMeasure F S true (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ pairIndicator (𝔉.U j')) α β) α β := by
  classical
  filter_upwards [𝔉.eventually_subgroup] with j' hj c α β
  obtain ⟨H, hH, o, cU, le, descentField1⟩ := hj
  obtain ⟨σ, t, A, B, hA, hB, eU⟩ := OneVal.boxes o cU le
  have d (s' : Bool) (γ : Pole p (F.Idx N)) := (ArtinAllFields.EF.Op.LocalMeasure.spec N F s' S (NormalClosureIntegers K)).dist γ
  have hind : (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) ∘ pairIndicator (𝔉.U j')) = (𝔉.U j').indicator 1 := by
    funext k; by_cases hk : k ∈ 𝔉.U j' <;> simp [pairIndicator, hk]
  have inner (k : GL (Fin N) K) : mu F (!true) S (NormalClosureIntegers K) (fun k' => (𝔉.U j').indicator (1 : GL (Fin N) K × GL (Fin N) K → E.𝔸 (NormalClosureIntegers K)) (k, k')) β =
      ∑ c ∈ t, if k ∈ A c then ArtinAllFields.EF.Op.meas F (!true) S (NormalClosureIntegers K) β (B c) else 0 := by
    have q : (fun k' => (𝔉.U j').indicator (1 : GL (Fin N) K × GL (Fin N) K → E.𝔸 (NormalClosureIntegers K)) (k, k')) =
        fun k' => ∑ c ∈ t, if k' ∈ B c then (A c).indicator 1 k else 0 :=
      funext fun k' => (eU _ k k').trans (Finset.sum_congr rfl fun c _ => by simp [Set.indicator_apply])
    rw [ArtinAllFields.EF.Op.mu, q, ArtinAllFields.EF.Op.adic_sum (d _ β) fun c hc => IsCont.of_isSchwartz (ArtinAllFields.Cx.Lc.IsSch.ite (hB c hc) _)]
    exact Finset.sum_congr rfl fun c hc => by
      rw [ArtinAllFields.EF.Op.adic_ite (d _ β) (hB c hc), Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
  set f : GL (Fin N) K → E.𝔸 (NormalClosureIntegers K) := fun k => mu F (!true) S (NormalClosureIntegers K)
    (fun k' => (𝔉.U j').indicator (1 : GL (Fin N) K × GL (Fin N) K → E.𝔸 (NormalClosureIntegers K)) (k, k')) β with hfdef
  have hf : IsCont (E.𝕀 (NormalClosureIntegers K)) f := by
    have : f = fun k => ∑ c ∈ t, if k ∈ A c then ArtinAllFields.EF.Op.meas F (!true) S (NormalClosureIntegers K) β (B c) else 0 := funext inner
    rw [this]; exact IsCont.sum fun c hc => IsCont.of_isSchwartz (ArtinAllFields.Cx.Lc.IsSch.ite (hA c hc) _)
  have hw := mu_translate (F := F) (s := true) (S := S) hf c⁻¹ 1 α
  have e1 : mu F true S (NormalClosureIntegers K) (fun x => f (c⁻¹ * x * 1)) α =
      PairMeasure F S true (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ pairIndicator (pieceT 𝔉 j' c)) α β := by
    simp only [PairMeasure, mul_one, f]
    congr 1; funext k; congr 1; funext k'
    by_cases hk : (c⁻¹ * k, k') ∈ 𝔉.U j'
    · have : (k, k') ∈ pieceT 𝔉 j' c := hk
      simp [pairIndicator, Set.indicator_of_mem hk, Set.indicator_of_mem this]
    · have : (k, k') ∉ pieceT 𝔉 j' c := hk
      simp [pairIndicator, Set.indicator_of_notMem hk, Set.indicator_of_notMem this]
  have e2 : (fun α β => PairMeasure F S true (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ pairIndicator (𝔉.U j')) α β) =
      fun α' β' => mu F true S (NormalClosureIntegers K) (fun k => mu F (!true) S (NormalClosureIntegers K) (fun k' => (𝔉.U j').indicator (1 : GL (Fin N) K × GL (Fin N) K → E.𝔸 (NormalClosureIntegers K)) (k, k')) β') α' := by
    funext α' β'; simp only [PairMeasure, hind]
  unfold trA
  rw [e2]
  simp only [Units.val_one] at hw
  have hu := HasAdicSumModPowers.unique (Classical.epsilon_spec (p := fun y => HasAdicSumModPowers (fun α' => algebraMap (Z2 p) (NormalClosureIntegers K)
    (𝔈.mat (F.mulMat ↑c⁻¹ 1) α' α) • mu F true S (NormalClosureIntegers K) (fun k => mu F (!true) S (NormalClosureIntegers K)
      (fun k' => (𝔉.U j').indicator (1 : GL (Fin N) K × GL (Fin N) K → E.𝔸 (NormalClosureIntegers K)) (k, k')) β) α') y) ⟨_, hw⟩) hw
  rw [hu, ← e1, mul_one, ← mul_assoc, ← Units.val_mul]
  simp

variable {F} in
def IsReps (𝔉 : Vec.Frame N F) (j j' : ℕ) (R : Finset (GL (Fin N) K)) : Prop :=
  (∀ r ∈ R, r ∈ Vec.cpt K N ∧ (r, 1) ∈ 𝔉.U j ∧ pieceT 𝔉 j' r ⊆ 𝔉.U j) ∧ ∀ k ∈ 𝔉.U j, ∃! r, r ∈ R ∧ k ∈ pieceT 𝔉 j' r

variable {F} in
def reps (𝔉 : Vec.Frame N F) (j j' : ℕ) : Finset (GL (Fin N) K) := Classical.epsilon (IsReps 𝔉 j j')

theorem reps_spec (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, ∀ᶠ j' in atTop, IsReps 𝔉 j j' (reps 𝔉 j j') :=
  (CosetApproximation.exists_reps 𝔉).mono fun _ h => h.mono fun _ h' => Classical.epsilon_spec h'

theorem pairMeasure_monomial_sub_sum_pieces_mem (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop,
    ∀ a ∈ Vec.cpt K N, ∀ b' ∈ Vec.cpt K N, ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ)
      (Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K), algebraMap _ ℂ_[p] ∘ Ω = stdFn 𝔉 j a b' m D → ∀ e : ℕ,
    ∀ᶠ j' in atTop, ∀ α β,
      PairMeasure F S true (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) α β - ∑ r ∈ reps 𝔉 j j', algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (Ω (r, 1)) *
                  PairMeasure F S true (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ pairIndicator (pieceT 𝔉 j' r)) α β ∈ E.𝕀 (NormalClosureIntegers K) ^ e := by
  classical
  filter_upwards [reps_spec F 𝔉, 𝔉.eventually_subgroup] with j hR hj a _ b' _ m D Ω hΩ e
  obtain ⟨H, -, o, cU, -, -⟩ := hj
  have hC : IsCompact ((fun k : GL (Fin N) K × GL (Fin N) K => k.1 * k.2) '' 𝔉.U j) := cU.image (by fun_prop)
  have hf : Continuous fun x : GL (Fin N) K => monom m D (a * x * b') := (CosetApproximation.continuous_monom m D).comp (by fun_prop)
  have hp0 : (0 : ℝ) < ‖(p : PadicAlgCl p) ^ e‖ := norm_pos_iff.2 (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p)))
  have hne : ∀ x : NormalClosureIntegers K, ‖algebraMap (NormalClosureIntegers K) ℂ_[p] x‖ = ‖(x : PadicAlgCl p)‖ := fun x => PadicComplex.norm_extends (p := p) _
  have dvd_of (e : ℕ) {x : NormalClosureIntegers K} (h : ‖algebraMap (NormalClosureIntegers K) ℂ_[p] x‖ ≤ ‖(p : PadicAlgCl p) ^ e‖) : (p : NormalClosureIntegers K) ^ e ∣ x :=
    NormalClosureIntegers.dvd_iff.2 (by rw [← hne]; simpa using h)
  have hout : ∀ k ∉ 𝔉.U j, Ω k = 0 := fun k hk => by
    have := congrFun hΩ k
    simp only [Function.comp_apply, stdFn, Set.indicator_of_notMem hk] at this
    exact Subtype.ext ((algebraMap (PadicAlgCl p) ℂ_[p]).injective (this.trans (map_zero _).symm))
  have hin : ∀ k ∈ 𝔉.U j, algebraMap (NormalClosureIntegers K) ℂ_[p] (Ω k) = monom m D (a * (k.1 * k.2) * b') := fun k hk =>
    (congrFun hΩ k).trans (Set.indicator_of_mem hk _)
  have cΩ : Continuous (algebraMap (NormalClosureIntegers K) ℂ_[p] ∘ Ω) := by
    rw [hΩ]; unfold stdFn
    exact continuous_indicator (by simp [(Vec.ThinOrderLinearAlgebra.clopen 𝔉 j).frontier_eq]) ((hf.comp (continuous_fst.mul continuous_snd)).continuousOn)
  have hΦ : IsCont (E.𝕀 (NormalClosureIntegers K)) (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) :=
    IsCont.of_near (HasCompactSupport.intro cU fun k hk => by simp [hout k hk]) fun e x => by
      have hpos : (0 : ℝ) < ‖(p : PadicAlgCl p) ^ e‖ := norm_pos_iff.2 (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p)))
      filter_upwards [Metric.tendsto_nhds.1 (cΩ.tendsto x) _ hpos] with y hy
      rw [Function.comp_apply, Function.comp_apply, ← map_sub]
      refine CosetApproximation.map_dvd_mem (dvd_of e ?_)
      rw [map_sub, ← dist_eq_norm]; exact hy.le
  filter_upwards [hR, 𝔉.eventually_subgroup, CosetApproximation.uniform 𝔉 hf hC hp0] with j' hR' hj' hu α β
  obtain ⟨H', -, o', cU', -, -⟩ := hj'
  have tP (r : GL (Fin N) K) : ArtinAllFields.Kron.IsTest Set.univ (pieceT 𝔉 j' r) := by
    let w : GL (Fin N) K × GL (Fin N) K ≃ₜ GL (Fin N) K × GL (Fin N) K := (Homeomorph.mulLeft r⁻¹).prodCongr (Homeomorph.refl _)
    exact ⟨w.isCompact_preimage.2 cU', o'.preimage w.continuous, Set.subset_univ _⟩
  have hΨ (r : GL (Fin N) K) : IsCont (E.𝕀 (NormalClosureIntegers K)) (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) ∘ pairIndicator (pieceT 𝔉 j' r)) := by
    have : (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) ∘ pairIndicator (pieceT 𝔉 j' r)) = fun y => if y ∈ pieceT 𝔉 j' r then 1 else 0 := by
      funext y; by_cases hy : y ∈ pieceT 𝔉 j' r <;> simp [pairIndicator, hy]
    rw [this]; exact IsCont.of_isSchwartz (ArtinAllFields.Cx.Lc.IsSch.ite (tP r) 1)
  refine CosetApproximation.pairMeasure_sub_sum_mem_of_congr S hΦ (fun r _ => hΨ r) (fun k => ?_) α β
  simp only [Function.comp_apply, ← map_mul, ← map_sum, ← map_sub]
  refine CosetApproximation.map_dvd_mem ?_
  by_cases hk : k ∈ 𝔉.U j
  · obtain ⟨r, ⟨hrR, hrk⟩, uni⟩ := hR'.2 k hk
    rw [Finset.sum_eq_single r (fun r' h' n => ?_) (fun n => absurd hrR n)]
    · have hr1 := (hR'.1 r hrR).2.1
      simp only [pairIndicator, Set.indicator_of_mem hrk, Pi.one_apply, mul_one]
      refine dvd_of e ?_
      rw [map_sub, hin k hk, hin _ hr1]
      have := (hu (r * 1) ⟨(r, 1), hr1, rfl⟩ (r⁻¹ * k.1, k.2) hrk).le
      simpa [mul_assoc] using this
    · have : k ∉ pieceT 𝔉 j' r' := fun h => n (uni r' ⟨h', h⟩)
      simp [pairIndicator, this]
  · rw [Finset.sum_eq_zero, hout k hk, sub_zero]
    · exact dvd_zero _
    · intro r hr
      have : k ∉ pieceT 𝔉 j' r := fun h => hk ((hR'.1 r hr).2.2 h)
      simp [pairIndicator, this]

theorem split_vec (hS : S.IsUniv) (𝔉 : Vec.Frame N F) {W : Vec.Pt K → ℤ → ℂ_[p]ˣ} {ε : ℕ → (NormalClosureIntegers K)ˣ} :
    ∀ᶠ j in atTop, ∀ c, ValAt F S 𝔉 W ε j c →
    ∀ a ∈ Vec.cpt K N, ∀ b' ∈ Vec.cpt K N, ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ)
      (Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K), algebraMap _ ℂ_[p] ∘ Ω = stdFn 𝔉 j a b' m D → ∀ e : ℕ,
    ∀ᶠ j' in atTop, ∀ c', ValAt F S 𝔉 W ε j' c' → ∀ α β,
      algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (eqUnit ε j c : NormalClosureIntegers K) * polePairVec F S 𝔉 j Ω α β - ∑ r ∈ reps 𝔉 j j',
        algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (Ω (r, 1)) * trA F S r (fun α β => algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K))
          (eqUnit ε j' c' : NormalClosureIntegers K) * polePairVec F S 𝔉 j' (pairIndicator (𝔉.U j')) α β) α β ∈ E.𝕀 (NormalClosureIntegers K) ^ e :=
  ArtinAllFields.EF.An.SplitVector.split_vec hS 𝔉 W ε (reps 𝔉) (reps_spec F 𝔉)

theorem split (hS : S.IsUniv) (𝔉 : Vec.Frame N F) {W : Vec.Pt K → ℤ → ℂ_[p]ˣ} {ε : ℕ → (NormalClosureIntegers K)ˣ} :
    ∀ᶠ j in atTop, ∀ c, ValAt F S 𝔉 W ε j c →
    ∀ a ∈ Vec.cpt K N, ∀ b' ∈ Vec.cpt K N, ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ)
      (Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K), algebraMap _ ℂ_[p] ∘ Ω = stdFn 𝔉 j a b' m D → ∀ e : ℕ,
    ∀ᶠ j' in atTop, ∀ c', ValAt F S 𝔉 W ε j' c' → ∃ R : Finset (GL (Fin N) K), ∀ α β,
      PairMeasure F S true (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) α β - ∑ r ∈ R, algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (Ω (r, 1)) *
                  PairMeasure F S true (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ pairIndicator (pieceT 𝔉 j' r)) α β ∈ E.𝕀 (NormalClosureIntegers K) ^ e ∧
      algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (eqUnit ε j c : NormalClosureIntegers K) * polePairVec F S 𝔉 j Ω α β - ∑ r ∈ R,
        algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (Ω (r, 1)) * trA F S r (fun α β => algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K))
          (eqUnit ε j' c' : NormalClosureIntegers K) * polePairVec F S 𝔉 j' (pairIndicator (𝔉.U j')) α β) α β ∈ E.𝕀 (NormalClosureIntegers K) ^ e := by
  filter_upwards [pairMeasure_monomial_sub_sum_pieces_mem F (S := S) 𝔉, split_vec F hS 𝔉 (W := W) (ε := ε)] with j hp hv c hc a ha b' hb' m D Ω hΩ e
  filter_upwards [hp a ha b' hb' m D Ω hΩ e, hv c hc a ha b' hb' m D Ω hΩ e] with j' h1 h2 c' hc'
  exact ⟨reps 𝔉 j j', fun α β => ⟨h1 α β, h2 c' hc' α β⟩⟩

theorem approx' (hS : S.IsUniv) (𝔉 : Vec.Frame N F) {W : Vec.Pt K → ℤ → ℂ_[p]ˣ} {ε : ℕ → (NormalClosureIntegers K)ˣ}
    (hV : ∀ᶠ j in atTop, ∃ c, ValAt F S 𝔉 W ε j c)
    (hI : ∀ᶠ j in atTop, ∀ c, ValAt F S 𝔉 W ε j c →
      ∀ Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K, algebraMap _ ℂ_[p] ∘ Ω = (𝔉.U j).indicator 1 → ∀ α β,
        PairMeasure F S true (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) α β =
          algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (eqUnit ε j c : NormalClosureIntegers K) * polePairVec F S 𝔉 j Ω α β) :
    ∀ᶠ j in atTop, ∀ c, ValAt F S 𝔉 W ε j c →
    ∀ a ∈ Vec.cpt K N, ∀ b' ∈ Vec.cpt K N, ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ)
      (Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K), algebraMap _ ℂ_[p] ∘ Ω = stdFn 𝔉 j a b' m D → ∀ α β,
      PairMeasure F S true (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) α β =
        algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (eqUnit ε j c : NormalClosureIntegers K) * polePairVec F S 𝔉 j Ω α β := by
  filter_upwards [split F hS 𝔉 (W := W) (ε := ε)] with j hsp c hc a ha b' hb' m D Ω hΩ α β
  rw [← sub_eq_zero]
  refine sep fun e => ?_
  obtain ⟨j', hj1, hj2, hj3, hj4⟩ := ((hsp c hc a ha b' hb' m D Ω hΩ e).and (hI.and (hV.and (pairMeasure_indicator_translate F (S := S) 𝔉)))).exists
  obtain ⟨c', hc'⟩ := hj3
  obtain ⟨R, hR⟩ := hj1 c' hc'
  obtain ⟨h1, h2⟩ := hR α β
  have hind : algebraMap _ ℂ_[p] ∘ pairIndicator (𝔉.U j') = (𝔉.U j').indicator 1 := by
    funext k
    by_cases hk : k ∈ 𝔉.U j' <;> simp [pairIndicator, Set.indicator_of_mem, Set.indicator_of_notMem, hk]
  have exists_opens_agree_mem (r : GL (Fin N) K) : PairMeasure F S true (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ pairIndicator (pieceT 𝔉 j' r)) α β =
      trA F S r (fun α β => algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (eqUnit ε j' c' : NormalClosureIntegers K) * polePairVec F S 𝔉 j' (pairIndicator (𝔉.U j')) α β) α β := by
    rw [hj4 r α β]
    congr 1
    funext α' β'
    exact hj2 c' hc' _ hind α' β'
  simp only [exists_opens_agree_mem] at h1
  have := Ideal.sub_mem _ h1 h2
  rwa [sub_sub_sub_cancel_right] at this

end ArtinAllFieldsProofs.AnalyticPairing
