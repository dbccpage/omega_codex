import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part27

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup ProPGrothendieck.CurveTowers.A.P ProPGrothendieck.CurveTowers.T.B
variable {p : ℕ} [hp : Fact p.Prime] {P D : Type} [Group P] [Group D]
theorem exists_mul_inv_mem_map_comap_inf {H I A L : Subgroup P} (q : H →* D) (W : Subgroup D) [W.Normal] {d₀ d₁ : H} (rd : W ⊔ Subgroup.closure {q d₀, q d₁} = ⊤) (a : d₀.1 ∈ A) (b : d₁.1 ∈ A) (l : A ≤ I ⊓ L) {u} (o : ∃ d ∈ I, u * d⁻¹ ∈ H ⊓ L) :
    ∃ d ∈ I, u * d⁻¹ ∈ (W.comap q).map H.subtype ⊓ L := by
  obtain ⟨d, i, o⟩ := o
  obtain ⟨w, w1, _, ⟨v, v1, rfl⟩, e⟩ := (Subgroup.normal_mul W _).le ((rd.ge.trans (sup_le_sup_left ((Subgroup.closure_le ((A.subgroupOf H).map q)).2 (by
    rintro _ (rfl | rfl)
    exacts [⟨d₀, a, rfl⟩, ⟨d₁, b, rfl⟩])) _)) (Subgroup.mem_top (q ⟨_, o.1⟩)))
  refine ⟨v * d, mul_mem (l v1).1 i, ?_⟩
  rw [mul_inv_rev, ← mul_assoc]
  exact ⟨⟨⟨_, o.1⟩ * v⁻¹, show q _ ∈ W by rw [map_mul, map_inv, ← e]; simpa using w1, rfl⟩, L.mul_mem o.2 (L.inv_mem (l v1).2)⟩
variable [TopologicalSpace P] [Pf P]
theorem exists_continuousHom_ne_one_of_conj_cusp {g m} (T : CuspidalExtension.ProPSurfaceGroup p g (m + 3) P) (V : Subgroup P) (y : V) {x : P} (e : y = x) (h : ∃ b v s, x = v * T.c b (ofAdd s) * v⁻¹) (n : y ≠ 1) : ∃ e : V →* Multiplicative ℤ_[p], Continuous e ∧ e y ≠ 1 := by
  obtain ⟨b, c, s, h⟩ := h
  obtain ⟨b', o⟩ := exists_ne b
  obtain ⟨f, hf⟩ := exists_hom_cusp_eq_ite T b b'
  refine ⟨f.toMonoidHom.comp V.subtype, f.continuous.comp continuous_subtype_val, fun k => n (Subtype.ext ?_)⟩
  have : s = 0 := by simpa [e, h, hf b s o.symm] using k
  simp [e, h, this]
theorem exists_cocycle_with_prescribed_values {n r} {w : Fin (n + 2) → P} (h : A.IsFreeProPOn₂ p w) {k k'} (o : k' ≠ k) (j : Fin r → Fin (n + 2)) (o' : ∀ i, j i ≠ k) {K : Subgroup P} [nK : K.Normal] (cK : IsClosed (K : Set P)) (m : Fin r → ℕ) (mK : ∀ i, w (j i) ^ m i ∈ K)
    (kn : ∀ (R : Subgroup P) [R.Normal], IsClosed (R : Set P) → (∀ i, w (j i) ^ m i ∈ R) → K ≤ R) (B : Subgroup P) (oB : IsOpen (B : Set P)) (le : K ≤ B) (α) :
    ∃ F : P → P ⧸ B → Multiplicative ℤ_[p], M2c F ∧ Continuous F ∧ F (w k) = α ∧ F (w k') = 1 ∧ ∀ k ∈ K, F k = 1 := by
  have : DiscreteTopology (P ⧸ B) := QuotientGroup.discreteTopology oB
  obtain ⟨F, f, c, v⟩ := exists_continuous_cocycle_basis_values (X := P ⧸ B) h (Pi.mulSingle k α)
  let R : Subgroup P := ⟨⟨⟨{k | k ∈ K ∧ F k = 1}, fun a b => ⟨mul_mem a.1 b.1, funext fun y => by rw [f, a.2, b.2]; simp⟩⟩, one_mem K, funext (m2_c1 f)⟩, fun {k} u => ⟨inv_mem u.1, funext fun y => by simpa [u.2] using m2_ci f k y⟩⟩
  have : R.Normal := ⟨fun k u g => ⟨nK.conj_mem _ u.1 g, funext fun y => by simpa [u.2] using cocycle_conj_eq_smul f (g := g⁻¹) (x := y) (Equiv.congr_fun (B.normalCore_eq_ker.le (Subgroup.normal_le_normalCore.2 le (inv_mem u.1))) _)⟩⟩
  exact ⟨F, f, c, by simp [v], by simp [v, o], fun k m => (kn R (cK.inter (isClosed_eq c continuous_const)) (fun i => ⟨mK i, funext (cocycle_pow_eq_one f (by simp [v, o']) _)⟩) m).2⟩
end ProPGrothendieck.CurveTowers.W
