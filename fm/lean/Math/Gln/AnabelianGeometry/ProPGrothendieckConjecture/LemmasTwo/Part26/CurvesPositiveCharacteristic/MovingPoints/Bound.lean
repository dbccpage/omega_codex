import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.FullFibre

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C Finsupp
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
open scoped Classical Matrix
theorem f2_bd {k : Type} [Field k] [IsAlgClosed k] {Y : Fn k} {r : ℕ} {M : Place k Y.F → Matrix (Fin r) (Fin r) Y.F} {E E' : Dv k Y.F} (e : (E : AuxiliaryDivisorType Y) = E') (h : Bd M E) : Bd M E' := by
  obtain ⟨y, y0, e⟩ := QuotientAddGroup.eq.1 e
  obtain ⟨v, v0, h⟩ := h
  refine ⟨y⁻¹ • v, smul_ne_zero (inv_ne_zero y0) v0, fun V i => ?_⟩
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  by_cases o : (M V *ᵥ v) i = 0
  · exact .inl (by rw [o, mul_zero])
  have a := (h V i).resolve_left o
  have b : -E V + E' V = ord V y := DFunLike.congr_fun e V
  exact .inr (by rw [ord_mul V (inv_ne_zero y0) o, ord_inv]; omega)
theorem f2_of (hs : HS) (pb : CurvePullbackStatement) (fs : FormalSolutionExists) (al : AlgebraicAndSeparable) (dg : FamilyDegree₂) (mn : SingleMinorStatement) (fo : FullFibreStatement) (sc : FinitelyManyTranslatesGood) (ws : WalkStep) : F2 := by
  intro p _ k _ _ _ Y d x dx r M E₀ bn gd
  obtain ⟨⟨t, ht⟩, ⟨K, hK⟩, -⟩ := hs p k Y d x dx
  obtain ⟨g, hg⟩ := riemann (k := k) (F := Y.F)
  lift g to ℕ using isGenus_nonneg hg
  obtain ⟨C, hC⟩ := mn p k Y d x dx r M (deg E₀ + g) bn
  refine ⟨g * C * g + 1, fun n n0 fin z hz => ?_⟩
  have n1 : n ≠ 0 := fun o => n0 (by rw [o, Nat.cast_zero])
  rcases (Nat.one_le_iff_ne_zero.2 n1).eq_or_lt with rfl | n2
  · rw [one_pow, mul_one]
    exact (Set.ncard_le_ncard (Set.sep_subset _ _) fin).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  obtain ⟨ψ, hψ⟩ := fs p k Y d x dx g t K hg ht hK n n0 n2
  obtain ⟨T, m, fa⟩ := al p k Y d x dx g t K hg ht hK n _ ψ hψ
  obtain ⟨d1, c₀, d2⟩ := dg p k Y d x dx g t K hg ht hK T n m n1 fa
  obtain ⟨V, S, s1, s2⟩ := fo k Y T (m none) fa.2
  choose u hu using fun V : Place k Y.F => exists_isUnif_thm V
  obtain ⟨su, d0, -⟩ := (pb k Y T).2 (m none) u hu
  obtain ⟨τ₁, t1⟩ := Finset.card_pos.1 (s1 ▸ Nat.pos_of_ne_zero d0)
  let π : Dv k Y.F →+ AuxiliaryDivisorType Y := QuotientAddGroup.mk' _
  let δ₀ : Dv k Y.F →+ ℤ := ⟨⟨deg, deg_zero⟩, deg_add⟩
  let δ : AuxiliaryDivisorType Y →+ ℤ := QuotientAddGroup.lift _ δ₀ (by rintro _ ⟨y, -, rfl⟩; exact deg_principal_divisor_eq_zero₃ y)
  have hδ : ∀ E, δ (π E) = deg E := fun _ => rfl
  generalize hA : PushforwardPlaceDivisor (fun i => m (some i)) 1 = A at d2
  have dA : ∀ τ, deg (A τ) = g := fun τ => by
    rw [← hA]
    refine (map_sum δ₀ _ _).trans ?_
    simp [δ₀, deg_single]
  let N : AddSubgroup (AuxiliaryDivisorType Y) := (nsmulAddMonoidHom n).ker
  have hN : ∀ c, c ∈ N ↔ n • c = 0 := fun _ => Iff.rfl
  have dN : ∀ c ∈ N, δ c = 0 := fun c o => (smul_eq_zero.1 ((map_nsmul δ n c).symm.trans (by rw [(hN c).1 o, map_zero]))).resolve_left n1
  let B := {b | ∃ E, b = π E ∧ Bd M E}
  have hB : ∀ E, π E ∈ B ↔ Bd M E := fun E => ⟨fun ⟨_, a, b⟩ => f2_bd a.symm b, fun o => ⟨E, rfl, o⟩⟩
  let a := fun τ => π (A τ₁) - π (A τ)
  have ha : ∀ τ, n • a τ = π (single ((m none).π τ) 1) - π (single V 1) := fun τ => by
    have := (d2 τ₁).symm.trans (d2 τ)
    change π _ = π _ at this
    rw [map_add, map_add, map_nsmul, map_nsmul, s2 _ t1] at this
    rw [smul_sub, sub_eq_sub_iff_add_eq_add, this, add_comm]
  have step := fun z (h : δ z = deg E₀) τ => ws _ _ N B S a (C * ∑ i, (m (some i)).dg) z (a τ) fin (fun i o => by rw [hN, ha, s2 i o, sub_self]) fun c o b => by
    obtain ⟨w, e⟩ : ∃ w, π w = z + c := QuotientAddGroup.mk'_surjective _ _
    have q : ∀ i, z + c + a i ∈ B ↔ Bd M (w + A τ₁ - A i) := fun i => by rw [← hB, map_sub, map_add, e, add_sub_assoc]
    have := hC T g (fun i => m (some i)) (w + A τ₁) τ (fun i j o => Option.some.inj (fa.1.1 o)) (by rw [deg_add, dA, ← hδ, e, map_add, h, dN c o, add_zero]) (hA ▸ (q τ).not.1 b)
    rw [hA] at this
    exact (Set.ncard_le_ncard (fun i o => (q i).1 o.2) this.1).trans this.2
  choose ρ hρ using (QuotientAddGroup.mk'_surjective _ : Function.Surjective π)
  obtain ⟨y, y1, y2⟩ := sc p k Y d x dx r M E₀ (fin.toFinset.image ρ) bn gd (Finset.forall_mem_image.2 fun c o => by rw [← hδ, hρ, dN c (fin.mem_toFinset.1 o)])
  have walk : ∀ (j : ℕ) (D : Dv k Y.F) z, 0 ≤ D → deg D = j → δ z = deg E₀ → n • (π y - z) + j • π (single V 1) = π D →
      S.card * {c ∈ N | z + c ∈ B}.ncard ≤ j * ((C * ∑ i, (m (some i)).dg) * Nat.card N) := fun j => by
    induction j with
    | zero =>
      intro D z h1 h2 _ h3
      rw [← eq_of_le_of_deg h1 (h2.trans deg_zero.symm).le, map_zero, zero_smul, add_zero] at h3
      rw [Set.eq_empty_of_forall_notMem (s := {c ∈ N | z + c ∈ B}) fun c o => y2 _ (Finset.mem_image_of_mem ρ (fin.mem_toFinset.2 (N.sub_mem o.1 h3))) ((hB _).1 (by
        rw [map_add, hρ]; convert o.2 using 1; abel))]
      simp
    | succ j ih =>
      intro D z h1 h2 h3 h4
      obtain ⟨U, o⟩ : ∃ U, D U ≠ 0 := not_forall.1 fun o => by
        rw [show D = 0 from Finsupp.ext o, deg_zero] at h2
        omega
      obtain ⟨τ, rfl⟩ := su U
      have := ih (D - single ((m none).π τ) 1) (z + a τ) (sub_nonneg.2 (Finsupp.le_def.2 fun W => by
        have : 0 ≤ D W := h1 W
        rw [single_apply]
        split_ifs with e
        · rw [e] at o; omega
        · exact this)) (by rw [deg_sub, h2, deg_single]; simp) (by rw [map_add, map_sub, hδ, hδ, dA, dA, sub_self, add_zero, h3]) (by
          rw [map_sub, ← h4, ← sub_sub, smul_sub _ _ (a τ), ha, succ_nsmul]; abel)
      have := step z h3 τ
      rw [Nat.succ_mul]
      omega
  have e : δ₀ (n • (y - z) + g • single V 1) = g := by
    rw [map_add, map_nsmul, map_nsmul]
    simp [δ₀, deg_single, deg_sub, y1, hz]
  obtain ⟨f, f0, hf⟩ := (riemannRochDim_pos_iff (n • (y - z) + g • single V 1)).1 (by
    have := hg.1 (n • (y - z) + g • single V 1)
    rw [show deg _ = _ from e] at this
    omega)
  have := walk g (n • (y - z) + g • single V 1 + dv k f) (π z) (fun W => neg_le_iff_add_nonneg'.1 (hf W)) (by rw [deg_add, deg_principal_divisor_eq_zero₃, add_zero]; exact e) hz (by
    rw [map_add π _ (dv k f), show π (dv k f) = 0 from (QuotientAddGroup.eq_zero_iff _).2 ⟨f, f0, rfl⟩, add_zero, map_add, map_nsmul, map_nsmul, map_sub])
  rw [s1, show {c ∈ N | π z + c ∈ B} = {c ∈ PicardTorsion Y n | ∃ E : Dv k Y.F, c = E ∧ Bd M (z + E)} from Set.ext fun c => and_congr_right fun _ =>
    ⟨fun o => ⟨ρ c, (hρ c).symm, (hB _).1 (by rwa [map_add, hρ])⟩, fun ⟨E, a, b⟩ => a ▸ (hB _).2 b⟩, show Nat.card N = (PicardTorsion Y n).ncard from Nat.card_coe_set_eq _] at this
  refine (Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero d0)).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  calc _ = _ := (mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ this
    _ = g * C * (PicardTorsion Y n).ncard * ((∑ i, (m (some i)).dg) * n ^ 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ d1
    _ = _ := by ring
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
