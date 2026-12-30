import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.UnramifiedClosure
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison.Fld
open Filter Topology Function Z.K NumberField Set
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [NumberField k] {σ : k →+* ℂ} {w : Z.K.Pl k}
  {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {C₀ : Type} [NormedField C₀] [NormedAlgebra (PadicAlgCl p) C₀] {B : P.Boundary p C₀} {X : CMTypeData k p} {f : ℕ} (T : FlipDat X B f)

def pl (u : Bool) : Z.K.Pl k := (existsUnique_induces X.ι (T.τ u 0)).exists.choose

theorem induces (u r) : Induces X.ι (T.τ u r) (pl T u) := by
  induction r with
  | zero => exact (existsUnique_induces X.ι (T.τ u 0)).exists.choose_spec
  | succ r ih => intro x; rw [← T.norm_c, T.succ, B.norm_ς, T.norm_c, ih x]

theorem τ_mem (u r) : T.τ u r ∈ X.Φ ↔ u = true := by cases u <;> simp [T.conj, X.type, T.mem]

theorem pl_mem_conn_iff (u) : pl T u ∈ X.conn ↔ u = true :=
  ⟨fun h => by_contra fun n => T.ordinary.subset ⟨h, _, mt (τ_mem T u 0).1 n, induces T u 0⟩, fun h => ⟨_, (τ_mem T u 0).2 h, induces T u 0⟩⟩

theorem mem_cm (cs r) : σ ∈ (T.cm cs r).Φ ↔ (σ ∈ X.Φ ↔ ∀ u, σ ≠ T.τ u r) := by
  have : ComplexEmbedding.conjugate σ = T.τ true r ↔ σ = T.τ false r := by rw [T.conj]; exact star_involutive.eq_iff
  simp [FlipDat.cm, CMTypeData.flip, this, and_comm]

theorem mixed_eq (hf : 2 ≤ f) (cs r) : (T.cm cs r).mixed = range (pl T) := by
  refine Subset.antisymm (fun w ⟨⟨a, ha, ia⟩, b, hb, ib⟩ => by_contra fun n => ?_) (range_subset_iff.2 fun u => ?_)
  · have : ∀ σ, Induces X.ι σ w → (σ ∈ (T.cm cs r).Φ ↔ σ ∈ X.Φ) := fun σ h => (mem_cm T cs r).trans
      (iff_true_right fun u e => n ⟨u, (existsUnique_induces X.ι σ).unique (e ▸ induces T u r) h⟩)
    exact T.ordinary.subset ⟨⟨a, (this a ia).1 ha, ia⟩, b, mt (this b ib).2 hb, ib⟩
  have a : T.τ u r ∈ (T.cm cs r).Φ ↔ u = false := by rw [mem_cm, τ_mem]; cases u <;> simp
  have b : T.τ u (r + 1) ∈ (T.cm cs r).Φ ↔ u = true := by
    rw [mem_cm, τ_mem]
    refine iff_true_right fun v e => ?_
    obtain rfl : u = v := Bool.eq_iff_iff.2 (by rw [← τ_mem T u (r + 1), e, τ_mem])
    have : f = 1 := by simpa using (τ_eq_iff T _ _ _).1 e
    omega
  cases u
  · exact ⟨⟨_, a.2 rfl, induces T _ _⟩, _, mt b.1 (by simp), induces T _ _⟩
  · exact ⟨⟨_, b.2 rfl, induces T _ _⟩, _, mt a.1 (by simp), induces T _ _⟩

variable {T} (U : Cyc K f T)

include U in
theorem Cyc.induces_iff (u) : Induces X.ι σ (pl T u) ↔ ∃ r, T.τ u r = σ := by
  refine ⟨fun h => ?_, fun ⟨r, e⟩ => e ▸ induces T u r⟩
  obtain ⟨-, i, d, hi⟩ := U.completion u
  obtain ⟨e, c, he⟩ := Ad.exists_extend i d (X.ι.comp σ) fun ε hε => by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (norm_p (p := p))
    refine ⟨‖i (p ^ n)‖, norm_pos_iff.2 ((map_ne_zero i).2 (by simp [hp.out.ne_zero])), fun x hx => ?_⟩
    rw [← U.norm, ← U.norm, hi, hi] at hx
    exact ((Ad.le_iff_of_one _ (X.ι.comp σ) (Ad.norm_le_one h) _ _).2
      ((Ad.le_iff_of_one _ (X.ι.comp (T.τ u 0)) (Ad.norm_le_one (induces T u 0)) _ _).1 hx.le)).trans_lt (by simpa using hn)
  obtain ⟨r, hr⟩ := U.surj ⟨e, RingHom.congr_fun (padic_ext (e.comp (algebraMap _ _)) (algebraMap _ _)
    (c.comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _))⟩
  exact ⟨r, RingHom.ext fun x => X.ι.injective ((hi r x).symm.trans ((DFunLike.congr_fun hr _).trans (he x)))⟩

open Classical in
theorem Cyc.component (u) : ∃ j : Af k →+* K, Continuous j ∧ (∀ r x, U.e r (j x) = padicEmb X.ι (T.τ u r) x) ∧
    (∀ r x, U.e r (j (algebraMap k _ x)) = X.ι (T.τ u r x)) ∧ (DenseRange fun x => j (algebraMap k _ x)) ∧
    (∀ S, j (idem S) = if pl T u ∈ S then 1 else 0) ∧
    ∀ x (m : k), ‖j x‖ ≤ ‖j (algebraMap k _ m)‖ ↔ Valued.v (x (pl T u)) ≤ (pl T u).valuation k m := by
  obtain ⟨-, i, d, hi⟩ := U.completion u
  obtain ⟨e, c, he, le, eq⟩ := padicEmb_spec (induces T u 0)
  obtain ⟨j, hj⟩ : ∃ j : Af k →+* K, ∀ x, U.e 0 (j x) = e (x (pl T u)) :=
    exists_lift (e.comp ⟨⟨⟨fun x : Af k => x (pl T u), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩) (U.e 0).toRingHom fun x =>
      ((pl T u).denseRange_algebraMap k).induction_on (p := fun y => e y ∈ range (U.e 0)) (x (pl T u))
        ((closedEmb _).isClosed_range.preimage c) fun y => ⟨i y, (hi 0 y).trans (he y).symm⟩
  have ji : ∀ x, j (algebraMap k _ x) = i x := fun x => (U.e 0).injective (((hj _).trans (he x)).trans (hi 0 x).symm)
  have cj : Continuous j := (closedEmb (U.e 0)).continuous_iff.2 ((Ad.continuous_padicEmb _ _).congr fun x => (eq x).trans (hj x).symm)
  refine ⟨j, cj, fun r => congrFun (denseRange_algebraMap.equalizer ((closedEmb (U.e r)).continuous.comp cj)
    (Ad.continuous_padicEmb _ _) (funext fun x => ?_)), by simpa only [ji], by simpa only [ji], fun S => ?_, fun x m => ?_⟩
  · obtain ⟨e, -, he, -, eq⟩ := padicEmb_spec (induces T u r)
    simp only [Function.comp, ji, hi, eq]; exact (he x).symm
  · refine (U.e 0).injective ((hj _).trans ?_)
    change e (if pl T u ∈ S then 1 else 0) = _
    split_ifs <;> simp
  · rw [← U.norm, ← U.norm, hj, hj, le, ← (pl T u).valuedAdicCompletion_eq_valuation' m]; rfl

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison.Fld
