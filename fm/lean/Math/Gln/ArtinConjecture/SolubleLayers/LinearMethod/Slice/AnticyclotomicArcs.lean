import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.FunctionalEquation.GaloisInvariance
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct)
open G.Can (BundledLayer Case Ker)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O O' ι κ σ : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}

theorem SliceFunctionalEquation.free {v : ι ⊕ σ → Marked p} {T : SliceModulus D} (h : IsPairs T v) {V A Z} (onto : Aux.Onto D.K.toSubgroup ℤ_[p] V A) (m : ∀ i, (pairs D v i).w ∈ V)
    (n : ∀ w ∈ A, w ∉ V) (st : IsStable D.Kc Z) (le : A ⊆ Z) (hz : ∀ i, (v (.inr i)).w ∈ Z) :
    IsFreeFamily p fun i => tt D Z (Sum.elim (fun i => (v (.inr i)).τ) (fun i => (v i).φ) i) := by
  have d := SliceEulerFactors.isDeep_pairs h.deep
  have inj := fun i j g (m : g ∈ D.K) e => h.distinct i j ⟨g, m, e⟩
  have anti (F : Cl D.K.toSubgroup Z →ₜ* Multiplicative ℤ_[p]) : ∃ l : D.T Z →ₜ* Multiplicative ℤ_[p], ∀ i,
      l (tt D Z (v i).τ) = F (cl _ Z (pairs D v (.inl i)).τ) * F (cl _ Z (pairs D v (.inr i)).τ) ∧
      l (tt D Z (v i).φ) = F (cl _ Z (pairs D v (.inl i)).φ) / F (cl _ Z (pairs D v (.inr i)).φ) :=
    (exists_anti st F).imp fun l e i => ⟨by rw [e _ (h.deep i).isTau.1.2, div_eq_mul_inv, ← map_inv, ← cl_inv, conj_inv]; rfl, e _ (h.deep i).isFrob.1⟩
  rintro (k | k)
  · choose c c1 c2 _ using fun i => (d i).exists_coords
    obtain ⟨F, hF⟩ := onto.exists_cl _ m inj (fun i => if i = .inl (.inr k) then (Aux.mulHom (.fst ℤ_[p] ℤ_[p]) continuous_fst).comp (c i) else 1) le fun i =>
      (em (i = .inl (.inr k))).imp (by rintro rfl; exact System.prime_subset (st.mono D.setting_le_conjugationFixedField) (hz k)) fun e _ _ => by rw [if_neg e]; rfl
    have a (i) : F (cl _ Z (pairs D v i).τ) = if i = .inl (.inr k) then .ofAdd 1 else 1 := by
      rw [hF i _ ⟨Place.I_le_D _ (d i).isTau.1.1, (d i).isTau.1.2⟩]; split_ifs
      exacts [congrArg (Aux.mulHom (.fst ℤ_[p] ℤ_[p]) continuous_fst) (c1 i _ rfl), rfl]
    have b (i) : F (cl _ Z (pairs D v i).φ) = 1 := by
      rw [hF i _ ⟨(d i).isFrob.mem_D, (d i).isFrob.1⟩]; split_ifs
      exacts [congrArg (Aux.mulHom (.fst ℤ_[p] ℤ_[p]) continuous_fst) (c2 i _ rfl), rfl]
    exact (anti F).imp fun l e => by simp [e, a, b]
  · obtain ⟨F, hF⟩ := onto.frob_basis _ _ (fun i => (d i).isFrob) m inj subset_rfl
    have a (i) := System.cl_tau (d i) (n _ · (m i))
    exact (anti ((IsFiniteZpModule.coord (Sum.inl k)).comp (F.comp (Cl.map le_rfl le)))).imp fun l e => by simp +contextual [e, a, hF]

theorem Meas.Laws.exists_arcs (hM : M.Laws) [IsLocalRing O] {x : Pt X O} (a : x.Anti) {w : ι → Marked p} {z : σ → Marked p}
    (h : IsPairs x.T (Sum.elim w z)) : ∃ T₁ T : SliceModulus D, x.T ≤ T₁ ∧ IsPairs T₁ (Sum.elim w z) ∧ IsPairs T w ∧
    T.S = T₁.S ∪ (⋃ i, (pairs D z i).w.prime D.K) ∧ (∀ t b, IsUnit ((M.sys t b .K).eul x.tw (T₁.S \ x.T.S))) ∧
    ∀ (O' : Type) [CommRing O'] (j : O →+* O') (u v : σ → O'), ∃ F : Pt X (PowerSeries O'), F.T = T ∧ F.Anti ∧
      (x.map j).tw.IsArc F.tw (pairs D z) (Sum.elim u u) (Sum.elim v (-v)) ∧
      ∀ i, F.tw.ch (pairs D w i).φ = .C (j (x.tw.ch (pairs D w i).φ)) := by
  obtain ⟨A, fA, onto, nA, un⟩ := SliceFunctionalEquation.exists_aux hM x (KuriharaNumbers.BoundaryExpansions.le_add (Q := pairs D (Sum.elim w z)))
  have fz := SliceFunctionalEquation.fine_pairs (z := z) (fun i => h.good (.inr i)) fun i => h.deep (.inr i)
  have h₁ : IsPairs (fA.md x.T) (Sum.elim w z) :=
    ⟨h.1, h.2, fun i m => m.elim (h.3 i) (nA _ · (KuriharaNumbers.BoundaryExpansions.mem_add (Q := pairs D (Sum.elim w z)) (.inl i))), h.4⟩
  refine ⟨fA.md x.T, fz.md (fA.md x.T), Set.subset_union_left, h₁,
    ⟨fun i => h.1 (.inl i), fun i => h.2 (.inl i), fun i m => m.elim (h₁.3 (.inl i)) fun m => ?_, fun i k m => ?_⟩,
    rfl, un _ fun _ m => m.1.resolve_left m.2, fun O' _ j u v => ?_⟩
  · obtain ⟨k | k, m⟩ := Set.mem_iUnion.1 m
    · cases h.4 (.inl (.inr k)) (.inl (.inl i)) m
    · cases h.4 (.inr (.inr k)) (.inl (.inl i)) m
  · exact Sum.inl_injective.sumMap Sum.inl_injective (h.4 (i.map .inl .inl) (k.map .inl .inl) (by cases i <;> cases k <;> exact m))
  let g := Sum.elim (fun i => (z i).τ) fun i => (Sum.elim w z i).φ
  obtain ⟨F, hT, aF, le, c0, c1, ch⟩ : ∃ F : Pt X (PowerSeries O'), F.T = fz.md (fA.md x.T) ∧ F.Anti ∧ ∃ le : x.T.lv ≤ F.T.lv,
      (∀ r, (F.f r).constantCoeff = j (x.f (KuriharaNumbers.lower le r))) ∧ (∀ a, F.tw.coef a = .C (j (x.tw.coef a))) ∧
      ∀ i, F.tw.ch (g i) = .C (j (x.tw.ch (g i))) * (1 + .C (Sum.elim u (Sum.elim 0 (-v)) i) * .X) := by
    obtain ⟨S, le, f, e⟩ := SliceFunctionalEquation.anti_iff.1 a
    let S' := fz.lev (fA.lev S)
    have l : (SliceFunctionalEquation.lv S').S ⊆ (fz.md (fA.md x.T)).lv.S := Set.union_subset_union_left _ (Set.union_subset_union_left _ le)
    obtain ⟨J, hJ⟩ := SliceFunctionalEquation.deform le_rfl le (j.comp f) (by exact fun _ m => .inl (.inl m)) (by exact fun _ m => .inl (.inl m)) l (g := g)
      (Sum.forall.2 ⟨fun i => (h.1 (.inr i)).isTau.1.2, fun i => (h.1 i).isFrob.1⟩)
      (SliceFunctionalEquation.free h onto KuriharaNumbers.BoundaryExpansions.mem_add nA (S'.cStable.isStable S'.level.stable) (fun _ m => .inl (.inr m))
        fun i => .inr (SliceFunctionalEquation.mem_primes (pairs D z) (.inl i))) (Sum.elim u (Sum.elim 0 (-v)))
    refine ⟨⟨_, J.comp (SliceFunctionalEquation.pr X le_rfl l)⟩, rfl, SliceFunctionalEquation.anti_iff.2 ⟨S', l, J, rfl⟩, fun _ m => .inl (.inl m), ?_⟩
    simp only [Pt.tw, e]; exact hJ
  simp only [g, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, map_zero, zero_mul, add_zero, mul_one] at ch
  have cx (i) := congrArg j (a.character_conj_mul_eq_one_of_anticyclotomic (h.1 i).isFrob.1)
  have cF (i) := aF.character_conj_mul_eq_one_of_anticyclotomic (h.1 i).isFrob.1
  simp only [j.map_mul, j.map_one, Sum.forall, Sum.elim_inl, Sum.elim_inr] at cx cF
  have τ {O : Type} [CommRing O] {x : Pt X O} (a : x.Anti) (i) : x.tw.ch (D.c * (z i).τ⁻¹ * D.c⁻¹) = x.tw.ch (z i).τ := by
    obtain ⟨S, -, f, e⟩ := a.exists_hom
    exact (e (D.cK ⟨(z i).τ, (h.1 (.inr i)).isTau.1.2⟩⁻¹)).trans (by rw [D.toT_cK_eq_inv, map_inv (D.toT S), inv_inv, ← e])
  have mp (g) : (x.map j).tw.ch g = j (x.tw.ch g) := rfl
  refine ⟨F, hT, aF, SliceFunctionalEquation.isArc le c0 c1 (fun i => show _ ∈ F.T.S from hT ▸ .inr (SliceFunctionalEquation.mem_primes _ i)) ?_ ?_, ?_⟩ <;>
    simp only [mp, pairs, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  · simp [τ a, τ aF, ch.1]
  · refine ⟨by simp [ch.2.2], fun i => ?_⟩
    have e : F.tw.ch (D.c * (z i).φ * D.c⁻¹) * (1 + .C ((-v) i) * .X) = .C (j (x.tw.ch (D.c * (z i).φ * D.c⁻¹))) :=
      (left_inv_eq_right_inv (by rw [← map_mul, cx.2, map_one]) (by rw [mul_left_comm, ← ch.2.2, cF.2]) (a := PowerSeries.C (j (x.tw.ch (z i).φ)))).symm
    have e0 := congrArg PowerSeries.constantCoeff e
    have e1 := congrArg (PowerSeries.coeff 1) e
    simp [PowerSeries.coeff_one_mul] at e0 e1 ⊢
    linear_combination e1 + v i * e0
  · exact ⟨ch.2.1, fun i => (left_inv_eq_right_inv (cF.1 i) (by rw [ch.2.1, ← map_mul, mul_comm, cx.1, map_one]))⟩

end ArtinSoluble.L.SliceTheory
