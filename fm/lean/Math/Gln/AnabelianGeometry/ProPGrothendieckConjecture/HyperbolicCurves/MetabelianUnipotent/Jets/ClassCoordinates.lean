import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Jets.IdentityComponent

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Asymptotics NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
theorem exists_triangular_flag_of_graphs {R M T : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] (Γ : T → Submodule R (M × R))
    (st : ∀ H : Submodule R M, H ≠ ⊥ → ∃ t, (∀ v ∈ H, ∃ μ, (v, μ) ∈ Γ t) ∧ ∃ v ∈ H, (v, 0) ∉ Γ t) (m : ℕ) : ∀ H : Submodule R M, m ≤ Module.rank R H →
    ∃ (t : Fin m → T) (B : Fin m → M) (μ : Fin m → R), ∀ n, B n ∈ H ∧ μ n ≠ 0 ∧ (B n, μ n) ∈ Γ (t n) ∧ ∀ k > n, (B k, 0) ∈ Γ (t n) := by
  induction m with
  | zero => exact fun _ _ => ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun n => n.elim0⟩
  | succ m ih =>
    intro H h
    obtain ⟨t, a, v, b, c⟩ := st H (by rintro rfl; simp at h)
    obtain ⟨μ, d⟩ := a v b
    let G := Γ t ⊓ H.comap (.fst R M R)
    let f := (LinearMap.snd R M R).comp G.subtype
    have e1 : Module.rank R H ≤ Module.rank R G := LinearMap.rank_le_of_surjective ((LinearMap.fst R M R).restrict fun _ o => o.2) fun ⟨w, o⟩ => (a w o).elim fun ν y => ⟨⟨_, y, o⟩, rfl⟩
    have e2 : Module.rank R f.ker ≤ Module.rank R ↥(H ⊓ (Γ t).comap (.inl R M R)) := LinearMap.rank_le_of_injective
      (((LinearMap.fst R M R).comp G.subtype).restrict fun ⟨⟨w, ν⟩, o⟩ y => ⟨o.2, (show ν = 0 from y) ▸ o.1⟩) fun w w' y =>
        Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val y) (w.2.trans w'.2.symm)))
    have e3 := h.trans (e1.trans (f.rank_range_add_rank_ker.ge.trans (add_le_add (f.range.rank_le.trans (Module.rank_self R).le) e2)))
    rw [Nat.cast_succ, add_comm 1, Cardinal.add_one_le_add_one_iff] at e3
    obtain ⟨t', B, ν, k⟩ := ih _ e3
    refine ⟨Fin.cons t t', Fin.cons v B, Fin.cons μ ν, Fin.cases ⟨b, fun o : μ = 0 => c (o ▸ d), d, Fin.cases (by simp) fun n _ => (k n).1.2⟩
      fun n => ⟨(k n).1.1, (k n).2.1, (k n).2.2.1, Fin.cases (by simp) fun i o => (k n).2.2.2 i (by simpa using o)⟩⟩
theorem adjugate_coord_mem_graph_of_triangular {C : Type} [Field C] {r : ℕ} (Γ : Fin r → Submodule C ((Fin r → C) × C)) (uq : ∀ n L, (0, L) ∈ Γ n → L = 0) (B : Matrix (Fin r) (Fin r) C) (μ : Fin r → C)
    (h : ∀ n, μ n ≠ 0 ∧ (B n, μ n) ∈ Γ n ∧ ∀ k > n, (B k, 0) ∈ Γ n) : B.det ≠ 0 ∧ ∀ j w, (∀ L, (∀ n < j, (w, 0) ∈ Γ n) → (w, L) ∈ Γ j → μ j * (w ᵥ* B.adjugate) j = B.det * L) ∧
      ((∀ n < j, μ n * (w ᵥ* B.adjugate) n = 0) → (w, μ j * (w ᵥ* B.adjugate) j / B.det) ∈ Γ j) := by
  have c : ∀ (α : Fin r → C) j, (∀ n < j, α n = 0) → (α ᵥ* B, μ j * α j) ∈ Γ j := fun α j o => by
    have := sum_mem (t := Finset.univ) fun k _ => show α k • (B k, if k = j then μ j else 0) ∈ Γ j by
      rcases lt_trichotomy k j with l | rfl | l
      · rw [o k l, zero_smul]; exact zero_mem _
      · rw [if_pos rfl]; exact Submodule.smul_mem _ _ (h k).2.1
      · rw [if_neg l.ne']; exact Submodule.smul_mem _ _ ((h j).2.2 k l)
    convert this using 1
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, Matrix.vecMul, dotProduct, mul_comm]
  have a : ∀ (α : Fin r → C) j L, (∀ n < j, α n = 0) → (α ᵥ* B, L) ∈ Γ j → μ j * α j = L := fun α j L o m => sub_eq_zero.1 (uq j _ (by simpa using sub_mem (c α j o) m))
  have b : ∀ (α : Fin r → C) n, (∀ k ≤ n, (α ᵥ* B, 0) ∈ Γ k) → α n = 0 := fun α n => by
    induction n using WellFoundedLT.induction with
    | ind n ih => exact fun o => (mul_eq_zero.1 (a α n 0 (fun k l => ih k l fun i y => o i (y.trans l.le)) (o n le_rfl))).resolve_left (h n).1
  have d : B.det ≠ 0 := fun o => by
    obtain ⟨α, n, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 o
    exact n (funext fun k => b α k fun i _ => e ▸ zero_mem _)
  refine ⟨d, fun j w => ?_⟩
  have e : w ᵥ* B.adjugate ᵥ* B = B.det • w := by simp [Matrix.adjugate_mul, Matrix.vecMul_smul]
  exact ⟨fun L o m => a _ j _ (fun n l => b _ n fun k y => by simpa [-Matrix.vecMul_vecMul, e] using (Γ k).smul_mem B.det (o k (y.trans_lt l))) (e ▸ (Γ j).smul_mem B.det m),
    fun o => by simpa [-Matrix.vecMul_vecMul, e, d, div_eq_inv_mul] using (Γ j).smul_mem B.det⁻¹ (c _ j fun n l => (mul_eq_zero.1 (o n l)).resolve_left (h n).1)⟩
theorem det_mul_eq_sum_adjugate_of_mulVec_eq_zero {D : Type} [CommRing D] {r : ℕ} (B : Matrix (Fin r) (Fin r) D) (μ ρ : Fin r → D) (j : Fin r) (h : ∀ k ≥ j, (B *ᵥ ρ) k = 0) :
    ∃ a : Fin r → D, ∀ m, B.det * (∏ n, μ n) * ρ m = ∑ n with n < j, a n * (μ n * B.adjugate m n) := by
  refine ⟨fun n => (B *ᵥ ρ) n * ∏ k ∈ Finset.univ.erase n, μ k, fun m => ?_⟩
  have e : ∑ n, B.adjugate m n * (B *ᵥ ρ) n = B.det * ρ m := by
    change (B.adjugate *ᵥ (B *ᵥ ρ)) m = _
    simp [Matrix.adjugate_mul, Matrix.smul_mulVec]
  rw [Finset.sum_filter_of_ne fun n _ o => lt_of_not_ge fun l => o (by simp [h n l]), mul_right_comm, ← e, Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ => by rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ n)]; ring
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {h r : ℕ} {x : Ix h → Y.Q} (fr : Y.IsSurfaceSystemOf ⊤ x) {A : Cu X Y.Q} (i : Ix h) (e : Fin r → Ix h)
  (V : A.P) (j : ℕ) (ψ ψ' : CharacterSpace₂ p (⊤ : Subgroup Y.Q)) {l : Y.Q → ℂ_[p]}
variable (x) in
def j3c : (Fin r → ℂ_[p]) →ₗ[ℂ_[p]] Y.Q → ℂ_[p] := Fintype.linearCombination _ fun k => kc ⊤ x i ψ.1 (e k)
include S fr
theorem coordinate_cocycle_spec (w) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ.1 (j3c x i e ψ w) ∧ j3c x i e ψ w ∘ x = ∑ k, w k • kv i (e k) (ψ.1 ∘ x - 1) ∧ ∀ W, A.bz ψ.1 (j3c x i e ψ w) W = ∑ k, w k * A.bz ψ.1 (kc ⊤ x i ψ.1 (e k)) W := by
  have k := fun k => kc_cocycle_and_comp_eq_kv characterDiscOfFreeGroup_holds S fr characteristic_top_surfaceGroup ψ.2.1 i (e k)
  have z := fun T => (cocycle_sum_and_linearForm_map_sum T w ψ.2.1 fun j => (k j).1).1
  refine ⟨z .univ, funext fun a => by simp [j3c, Fintype.linearCombination_apply, ← fun j => (k j).2], fun W => ?_⟩
  rw [j3c, Fintype.linearCombination_apply]
  induction (Finset.univ : Finset (Fin r)) using Finset.cons_induction with
  | empty => exact formValue_zero_cocycle ψ.2.1 W
  | cons a T _ ih => rw [Finset.sum_cons, Finset.sum_cons, twistedForm_smul_add A Y.odd W _ (k a).1 (z T), ih]
def jetCoeffGraph : Submodule ℂ_[p] ((Fin r → ℂ_[p]) × ℂ_[p]) where
  carrier := {y | (∀ n < j, isJetCoefficient V ψ.1 (j3c x i e ψ y.1) n 0) ∧ isJetCoefficient V ψ.1 (j3c x i e ψ y.1) j y.2}
  zero_mem' := by simpa using ⟨fun _ _ => isJetCoefficient_zero ψ.2.1, isJetCoefficient_zero ψ.2.1⟩
  add_mem' a b := by
    have := fun {n L L' w w'} => isJetCoefficient_smul_add (V := V) (j := n) (L := L) (L' := L') 1 (coordinate_cocycle_spec (A := A) S fr i e ψ w).1 (coordinate_cocycle_spec (A := A) S fr i e ψ w').1
    exact ⟨fun n l => by simpa using this (a.1 n l) (b.1 n l), by simpa using this a.2 b.2⟩
  smul_mem' c _ a := by
    have := fun {n L w} y => isJetCoefficient_smul_add (V := V) (j := n) (L := L) c (coordinate_cocycle_spec (A := A) S fr i e ψ w).1 ψ.2.1 y (isJetCoefficient_zero ψ.2.1)
    exact ⟨fun n l => by simpa using this (a.1 n l), by simpa using this a.2⟩
variable {i e V j ψ ψ'}
theorem galois_mem_jetCoeffGraph (tg : A.IsProPGroupOfCurve₂) (en : EnumeratesComplementOfPair₂ i e) {s g : X.Au} {κ : MulAut Y.Q} (ga : A.IsCompatibleAutomorphismPair s κ) (st : s A.t = A.t) (hg : g ∈ A.J) (v : s • V.1 = g • V.1) (o : ∀ u, ψ'.1 (κ u) = X.res s • ψ.1 u)
    (t : ∀ n ≤ j, isJetCoefficient V ψ.1 (ψ.1 - 1) n 0 ∧ isJetCoefficient V ψ'.1 (ψ'.1 - 1) n 0) {w L} (m : (w, L) ∈ jetCoeffGraph S fr i e V j ψ) :
    (my ⊤ x i e κ ψ'.1 *ᵥ (X.res s • w), (ψ'.1 (x i) - 1) ^ 2 * (X.res s • L / (cyclotomicScalar (X.res s) * ψ'.1 (A.π g)))) ∈ jetCoeffGraph S fr i e V j ψ' := by
  have ci : Continuous κ.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv) ga.1
  have z := (coordinate_cocycle_spec (A := A) S fr i e ψ w).1
  have z' : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ'.1 ((galoisExtendCompletion (X.res s) ∘ j3c x i e ψ w) ∘ κ.symm) := d1_mono le_rfl (cocycle_comp_mulAut (cocycle_galoisExtendCompletion z _) _ ci (characteristic_top_surfaceGroup _ ci)) fun u m =>
    (congrArg ψ'.1 (κ.apply_symm_apply u)).symm.trans (o _)
  have q : ∀ k, kc ⊤ x i (ψ'.1 ∘ κ) k = galoisExtendCompletion (X.res s) ∘ kc ⊤ x i ψ.1 k := fun k => funext fun u => by
    have a := kc_cocycle_and_comp_eq_kv characterDiscOfFreeGroup_holds S fr characteristic_top_surfaceGroup ψ.2.1 i k
    have a' := kc_cocycle_and_comp_eq_kv characterDiscOfFreeGroup_holds S fr characteristic_top_surfaceGroup (cocycle_comp_mulAut ψ'.2.1 κ ga.1 (characteristic_top_surfaceGroup κ ga.1)) i k
    refine ((((systemsCocyclesSecondHomology_holds p Y ⊤).2 h x fr).2.2.1 _ _ _ _ (cocycle_galoisExtendCompletion a.1 (X.res s)) a'.1 (funext fun i => (o _).symm)).2 ?_ trivial).symm
    rw [Function.comp_assoc, a.2, a'.2]
    refine (ringHom_comp_koszulVector (galoisExtendCompletion (X.res s)) _ _).trans (congrArg _ (funext fun j => ?_))
    simp only [Function.comp_apply, Pi.sub_apply, Pi.one_apply, map_sub, map_one, o]; rfl
  have b : my ⊤ x i e κ ψ'.1 *ᵥ (X.res s • w) = cohomologyCoordMap i e (ψ'.1 ∘ x - 1) (((galoisExtendCompletion (X.res s) ∘ j3c x i e ψ w) ∘ κ.symm) ∘ x) := by
    rw [show (_ ∘ κ.symm) ∘ x = ∑ k, (X.res s • w) k • (kc ⊤ x i (ψ'.1 ∘ κ) (e k) ∘ κ.symm) ∘ x from funext fun a => by
      simp [q, j3c, Fintype.linearCombination_apply, padicAbsGalois_smul_def], map_sum]
    funext a
    simp only [map_smul, Finset.sum_apply]
    exact Finset.sum_congr (s₁ := .univ) rfl fun k _ => mul_comm (my ⊤ x i e κ ψ'.1 a k) ((X.res s • w) k)
  have G := fun n (l : n ≤ j) L (y : isJetCoefficient V ψ.1 _ n L) => isJetCoefficient_galois_transform ga st hg z z' (fun u => ⟨o u, by simp; rfl⟩) tg v (t n l).1 y
  generalize (galoisExtendCompletion (X.res s) ∘ j3c x i e ψ w) ∘ κ.symm = c at z' b G
  have z1 := d1_lin (-((ψ'.1 (x i) - 1) * c (x i))) (cocycle_character_sub_one₂ z') ψ'.2.1
  have a := coordinate_cocycle_spec (A := A) S fr i e ψ' (cohomologyCoordMap i e (ψ'.1 ∘ x - 1) (c ∘ x))
  have f := funext fun u => twisted_cocycle_eqOn_of_comp_eq fr a.1 (d1_lin ((ψ'.1 (x i) - 1) ^ 2) z' z1) (by
    rw [a.2.1, ← smul_eq_sum_cohomologyCoordMap_smul_koszulVector en (q1_rel fr z')]; funext k; simp; ring) (show u ∈ _ from trivial)
  replace G := fun n l L y => isJetCoefficient_smul_add ((ψ'.1 (x i) - 1) ^ 2) z' z1 (G n l L y) (isJetCoefficient_smul_add _ (cocycle_character_sub_one₂ z') ψ'.2.1 (t n l).2 (isJetCoefficient_zero z'))
  rw [← show j3c x i e ψ' _ = _ • c + _ from f, ← b] at G
  exact ⟨fun n l => by simpa [padicAbsGalois_smul_def] using G n l.le 0 (m.1 n l), by simpa using G j le_rfl L m.2⟩
end ProPGrothendieck.HyperbolicCurves
