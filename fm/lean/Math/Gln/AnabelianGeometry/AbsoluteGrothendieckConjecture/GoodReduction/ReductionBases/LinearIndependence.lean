import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.ReductionBases.Coordinates

namespace AbsoluteGrothendieck.ReductionOfPlaces
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus LL dm)
open AbsoluteGrothendieck.ClassGroupPTorsion.C (poleDivisor₇)
open AbsoluteGrothendieck.CurvePicardCorrespondences (Cv)
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {κ : Type} [Field κ] [IsAlgClosed κ] {X : Cv k} {Y : Cv κ}
  (R : ReductionValuationRing X Y)

theorem on_red {ι : Type} (e : ι → R.O) (he : LinearIndependent κ fun i : ι => R.r (e i)) (o : R.O) (x : ι →₀ k)
    (hx : Finsupp.linearCombination k (fun i : ι => (e i : X.F)) x = (o : X.F)) :
    ∃ y : ι →₀ κ, Finsupp.linearCombination κ (fun i : ι => R.r (e i)) y = R.r o ∧
      ∀ j : ι, (x j = 0 → y j = 0) ∧ (x j = 1 → y j = 1) := by
  have hs : ∑ i ∈ x.support, x i • (e i : X.F) = (o : X.F) := hx
  have hO : ∀ i : ι, algebraMap k X.F (x i) ∈ R.O := fun i => by
    by_cases hi : x i = 0
    · rw [hi, map_zero]
      exact R.O.zero_mem
    · exact on_coord R e he x.support x (hs ▸ o.2) i (Finsupp.mem_support_iff.2 hi)
  choose d hd using fun i : ι => R.cst _ (hO i)
  have h0 : ∀ j : ι, x j = 0 → d j = 0 := fun j hj => by
    have h4 := hd j
    rw [show (⟨_, hO j⟩ : R.O) = 0 from Subtype.ext (by simp [hj]), map_zero] at h4
    simpa using h4.symm
  have h1 : ∀ j : ι, x j = 1 → d j = 1 := fun j hj => by
    have h4 := hd j
    rw [show (⟨_, hO j⟩ : R.O) = 1 from Subtype.ext (by simp [hj]), map_one] at h4
    simpa using h4.symm
  refine ⟨Finsupp.onFinset x.support d fun i hi => Finsupp.mem_support_iff.2 fun h => hi (h0 i h), ?_,
    fun j => ⟨h0 j, h1 j⟩⟩
  have e1 : o = ∑ i ∈ x.support, ⟨_, hO i⟩ * e i := Subtype.ext (by
    rw [← hs]
    refine Eq.trans ?_ (map_sum R.O.subtype _ _).symm
    exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _)
  rw [Finsupp.linearCombination_onFinset, e1, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hd, Algebra.smul_def]

theorem on_ind {ι : Type} (e : ι → R.O) (he : LinearIndependent κ fun i : ι => R.r (e i)) (n : ℕ) :
    ∀ W : Submodule k X.F, FiniteDimensional k W → n ≤ Module.finrank k W →
    W ≤ LinearMap.range (Finsupp.linearCombination k fun i : ι => (e i : X.F)) →
    ∃ b : Fin n → R.O, LinearIndependent κ (fun i : Fin n => R.r (b i)) ∧ ∀ i : Fin n, (b i : X.F) ∈ W := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 (on_indep R e he))
  obtain ⟨g', hg'⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 he)
  have hg1 := fun x : ι →₀ k => LinearMap.congr_fun hg x
  have hg2 := fun x : ι →₀ κ => LinearMap.congr_fun hg' x
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hg1 hg2
  induction n with
  | zero => exact fun W _ _ _ => ⟨fun i => i.elim0, linearIndependent_empty_type, fun i => i.elim0⟩
  | succ n ih =>
    intro W _ hn hE
    have hW : W ≠ ⊥ := by
      rintro rfl
      simp at hn
    obtain ⟨f, hf, hf0⟩ := W.ne_bot_iff.1 hW
    obtain ⟨x, rfl⟩ := hE hf
    have hx0 : x ≠ 0 := fun h => hf0 (by rw [h, map_zero])
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hx0
    obtain ⟨j, hj, hj0, hm⟩ := on_max R x.support x i hi (Finsupp.mem_support_iff.1 hi)
    obtain ⟨o, -, e1⟩ := on_core R e he x.support x j hj hj0 hm
    have e2 : Finsupp.linearCombination k (fun i : ι => (e i : X.F)) ((x j)⁻¹ • x) = (o : X.F) := by
      have e3 : Finsupp.linearCombination k (fun i : ι => (e i : X.F)) x = algebraMap k X.F (x j) * (o : X.F) := e1
      rw [map_smul, e3, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hj0, one_smul]
    have hoW : (o : X.F) ∈ W := by
      rw [← e2, map_smul]
      exact W.smul_mem _ hf
    let φ : W →ₗ[k] k := (Finsupp.lapply j ∘ₗ g) ∘ₗ W.subtype
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 := (LinearMap.range φ).finrank_le
    rw [Module.finrank_self] at h2
    obtain ⟨b, hb, hbW⟩ := ih ((LinearMap.ker φ).map W.subtype) inferInstance
      (by rw [Submodule.finrank_map_subtype_eq]; omega) ((Submodule.map_subtype_le _ _).trans hE)
    refine ⟨Fin.cons o b, ?_, fun i => Fin.cases hoW (fun j => Submodule.map_subtype_le _ _ (hbW j)) i⟩
    have e4 : (fun i : Fin (n + 1) => R.r ((Fin.cons o b : Fin (n + 1) → R.O) i)) =
        Fin.cons (R.r o) fun i : Fin n => R.r (b i) := funext fun i => Fin.cases rfl (fun _ => rfl) i
    rw [e4]
    refine hb.finCons fun h => ?_
    have h5 : R.r o ∈ LinearMap.ker (Finsupp.lapply j ∘ₗ g' : Y.F →ₗ[κ] κ) := by
      refine Submodule.span_le.2 ?_ h
      rintro _ ⟨l, rfl⟩
      obtain ⟨w, hw, e5⟩ := hbW l
      obtain ⟨z, hz⟩ := hE (Submodule.map_subtype_le _ _ (hbW l))
      obtain ⟨y, hy, hy2⟩ := on_red R e he (b l) z hz
      have h6 : g (b l : X.F) j = 0 := by
        rw [← e5]
        exact hw
      rw [← hz, hg1] at h6
      show g' (R.r (b l)) j = 0
      rw [← hy, hg2]
      exact (hy2 j).1 h6
    obtain ⟨y, hy, hy2⟩ := on_red R e he o _ e2
    have h7 : g' (R.r o) j = 0 := h5
    rw [← hy, hg2, (hy2 j).2 (by simp [hj0])] at h7
    exact one_ne_zero h7

end
end AbsoluteGrothendieck.ReductionOfPlaces
