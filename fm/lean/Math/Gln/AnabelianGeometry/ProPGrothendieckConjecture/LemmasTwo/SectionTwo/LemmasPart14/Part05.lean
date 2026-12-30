import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart14.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative PadicInt ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem exists_fixed_root_one_sub_root_of_unity {p : ℕ} [hp : Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] [Pf V] {T : CuspidalExtension.ProPSurfaceGroup p 0 3 V} {Φ} (h : ShiftedCocycle T Φ) {κ : AbsoluteGenusZero.CuspidalAut T} (x : κ.1.2.1 = 1) (kp : AbsoluteGenusZero.CuspidalAut.PreservesLayerAndCuspClasses κ ⊤) (k0 : κ.1.2.2 (nmA T 0) = nmA T 0) {q} (k1 : κ.1.2.2 (nmA T 1) = q • nmA T 1)
    (m : q ∈ degreePBranchedCover T) (z : ∀ i ≠ 0, Φ q i = 0) {k : Type} [Field k] {u : _ → AbsoluteGenusZero.Cusp₂ T → k} {ζ} (A : At u ζ) {g} (ta : TransportsAllCrossRatios u g κ) (j : ℕ) : ∃ ρ, ρ ^ p ^ j = 1 - ζ 1 ∧ g ρ = ρ := by
  have : Fact (1 < p ^ 1) := ⟨by simpa using hp.out.one_lt⟩
  have nc : ∀ {i j : Fin 3}, i ≠ j → ∀ O, ¬ SameCuspClass O (nmA T i) (nmA T j) := fun n O => by simpa using not_cl_smul_nmA_of_ne T n 1 O
  have t0 : AbsoluteGenusZero.ThreeDistinctCuspClasses ⊤ (nmA T 0) (nmA T 2) (nmA T 1) := ⟨not_cl_top_nmA_zero_two T, nc (by decide) _, nc (by decide) _⟩
  have L0 : nmL T (T.c 0 (ofAdd 1)) = 1 := by simp [nmL_c_ofAdd_one]
  have Li : ∀ y, nmL T y⁻¹ = -nmL T y := fun y => ((lk_top₂ T).ps _ _).inv trivial
  have Lk : ∀ y, nmL T (κ.1.1 y) = nmL T y := fun y => by
    have := (((lz_holds₂ T ⊤ .top).2.2.2 κ).2 (nmA T 0) (nmA T 2)).2.1 y trivial
    rwa [AbsoluteGenusZero.CuspidalAut.mp_top, ps_congr (kp.2 _) (kp.2 _), x, Units.val_one, one_mul] at this
  have c0 : κ.1.1 (T.c 0 (ofAdd 1)) = T.c 0 (ofAdd 1) := by have := κ.2.2.2 (nmA T 0) 1; rwa [k0, x, Units.val_one, one_mul] at this
  have mo : ∀ y, κ.1.1 y * q * y⁻¹ ∈ degreePBranchedCover T := fun y => (mem_degreePBranchedCover_iff T).2 (by simp [nm_add, Li, Lk, (mem_degreePBranchedCover_iff T).1 m])
  have mv : ∀ y, κ.1.2.2 (y • nmA T 1) = (κ.1.1 y * q * y⁻¹) • y • nmA T 1 := fun y => by rw [AbsoluteGenusZero.CuspidalAut.smul, k1, mul_smul, mul_smul, inv_smul_smul]
  have kO : AbsoluteGenusZero.CuspidalAut.PreservesLayerAndCuspClasses κ (degreePBranchedCover T) := ⟨(lz_holds₂ T).keepsLayer_sb .top kp _ _ 1, fun a => by
    obtain ⟨i, y, rfl⟩ := exists_eq_smul_standard_place T a
    have c : SameCuspClass ⊤ (y • nmA T i) (nmA T i) := ⟨y, trivial, rfl⟩
    fin_cases i
    exacts [((lk_top₂ T).fst (not_cl_top_nmA_zero_two T) 1 ((kp.2 _).trans c)).trans ((lk_top₂ T).fst (not_cl_top_nmA_zero_two T) 1 c).symm, ⟨_, mo y, mv y⟩, ((lk_top₂ T).snd (not_cl_top_nmA_zero_two T) 1 ((kp.2 _).trans c)).trans ((lk_top₂ T).snd (not_cl_top_nmA_zero_two T) 1 c).symm]⟩
  have s : AbsoluteGenusZero.ThreeDistinctCuspClasses (degreePBranchedCover T) (nmA T 1) (nmA T 2) (nmA T 0) := ⟨nc (by decide) _, nc (by decide) _, nc (by decide) _⟩
  have t : AbsoluteGenusZero.ThreeDistinctCuspClasses (degreePBranchedCover T) (nmA T 1) (nmA T 2) (T.c 0 (ofAdd 1) • nmA T 1) := ⟨s.1, fun o => by simpa [L0] using toZModPow_one_eq_zero_iff.2 (L0 ▸ ((lk_top₂ T).sameCuspClass_smul_iff_pow_dvd t0 1 trivial).1 o :), not_cl_smul_nmA_of_ne T (by decide) _ _⟩
  have e := ((lz_holds₂ T).mv (ly_degreePBranchedCover T) A kO s t (one_mem _) (mo _) (k0.trans (one_smul _ _).symm) (mv _) j).2
  rw [((lk_degreePBranchedCover T).ps _ _).one, ← h.ps1 (mo _), c0, h.y0 m z, mul_right_inj' (pow_ne_zero _ ((A.prim j).ne_zero (NeZero.ne _)))] at e
  refine ⟨_, (A.root _ _ _ _ _ j (ly_degreePBranchedCover T) s t).trans ?_, (ta _ _ _ _ _ (.step j (ly_degreePBranchedCover T) s.1) (s.mono (coveringSubgroup_le j)) (t.mono (coveringSubgroup_le j))).symm.trans e⟩
  have d := A.deck ⊤ _ _ _ _ 1 .top t0 t0 (T.c 0 (ofAdd 1)) trivial
  rw [show ps ⊤ _ _ _ = 1 from L0, (primitiveRoot_pow_eq_pow_iff_zmod_eq (A.prim 1) (NeZero.ne _) (b := 1)).2 ((cast_appr_eq_toZModPow 1 1).trans (by simp)), pow_one] at d
  have sp := fun {a b} (n : ¬ SameCuspClass (degreePBranchedCover T) a b) => sub_ne_zero.2 (mt (A.sep _ a b (ly_degreePBranchedCover T)).1 n)
  have a1 := sp s.1
  have a2 := sp s.2.1
  have a3 := sp t.2.2
  have a4 := sp (mt SameCuspClass.symm s.2.1)
  change xr (u (degreePBranchedCover T) _) (u (degreePBranchedCover T) _) (u (degreePBranchedCover T) _) (u (degreePBranchedCover T) _) = _ * xr (u (degreePBranchedCover T) _) (u (degreePBranchedCover T) _) (u (degreePBranchedCover T) _) (u (degreePBranchedCover T) _) at d
  simp only [cr, xr] at d ⊢
  rw [mul_comm (_ - u _ (nmA T 2)) (u _ (nmA T 1) - _), mul_comm (u _ (nmA T 1) - u _ (nmA T 2)), div_self (mul_ne_zero a4 a1), mul_one] at d
  rw [← d]; field_simp; ring
end ProPGrothendieck.MotivicMarkedExtensions.G
