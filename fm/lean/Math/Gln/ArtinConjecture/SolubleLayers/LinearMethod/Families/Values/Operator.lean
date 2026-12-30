import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Summands.KernelEigenvalue
namespace ArtinSoluble.L.Fam.Source
variable {p : ℕ} [Fact p.Prime] {B : Base p} (𝔰 : Source B) {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {ν : Ch L}

open Op.OperatorSummands Matrix
open ArtinGalois.Z (auxiliaryObject₂)

theorem eigen_eq {K : Type} [Field K] [NumberField K] (w : RamanujanSelberg.Pl K) (H : Polynomial ℂ_[p]) {b j : ℕ} (h : j ≤ 2 * b + 1) :
    Op.eigen w (H.comp (.C ((Ideal.absNorm w.asIdeal : ℂ_[p]) ^ b) * .X)) j =
      (-1) ^ j * (Ideal.absNorm w.asIdeal : ℂ_[p]) ^ (j * (2 * b + 1 - j) / 2) * H.coeff j := by
  have q0 : (Ideal.absNorm w.asIdeal : ℂ_[p]) ≠ 0 := by simpa [Ideal.absNorm_eq_zero_iff] using w.ne_bot
  have : j * (2 * b + 1 - j) / 2 + j.choose 2 = b * j := by
    obtain rfl | pos := j.eq_zero_or_pos
    · simp
    rw [Nat.choose_two_right, ← Nat.add_div_of_dvd_left j.even_mul_pred_self.two_dvd, ← mul_add, show 2 * b + 1 - j + (j - 1) = 2 * b by omega]
    exact Nat.div_eq_of_eq_mul_left two_pos (by ring)
  rw [Op.eigen, Polynomial.comp_C_mul_X_coeff, ← pow_mul, ← this, pow_add]; field_simp

open Op Filter Topology in
open ArtinGalois.Z (cpt) in
theorem isStd_of_level {K : IntermediateField ℚ Qb} [NumberField K] {N} {R δ : Type} [CommRing R] [Fintype δ] [DecidableEq δ] {L : Op.Level K N R δ}
    {ϰ : L.U →* Rˣ} {S : Set (RamanujanSelberg.Pl K)} (hS : S.Finite) (h : ArtinGalois.Z.IsLevelK S L.U ϰ)
    (hσ : ∀ u : L.U, Op.part (Op.tame p K) u.1 = u.1 → L.σ u = (ϰ u : R) • 1) : L.IsStd p (S ∩ Op.tame p K) ϰ := by
  obtain ⟨J, J', o, f, -, m, t⟩ := h
  refine ⟨fun u h w => (o w).2.1 ((m u).1 h w), fun T u h => (m _).2 fun w => ?_, fun a h => ⟨⟨_, (m _).2 fun w => ?_⟩, rfl, t _ fun w s => ?_⟩,
    (IsLocallyConstant.iff_eventually_eq _).2 fun u => ?_, hσ⟩
  · rw [AdelicRules.cpt_part]; split_ifs; exacts [(m u).1 h w, one_mem _]
  · rw [AdelicRules.cpt_part]; split_ifs with k; exacts [(f w fun s => k.2 ⟨s, k.1⟩).ge (h w), one_mem _]
  · rw [AdelicRules.cpt_part, if_neg fun k => k.2 ⟨s, k.1⟩]; exact one_mem _
  have c (w) : Tendsto (fun v : L.U => cpt w (u⁻¹ * v).1) (𝓝 u) (𝓝 1) :=
    have c : Continuous (cpt (N := N) w) := .units_map _ (continuous_id.matrix_map (AdelicRules.continuous_ev w))
    (c.comp (continuous_const_mul u⁻¹).subtype_val).tendsto' _ _ (by simp)
  filter_upwards [hS.eventually_all.2 fun w _ => (c w).eventually_mem ((o w).2.2.mem_nhds (J' w).one_mem)] with v h
  rw [← mul_inv_cancel_left u v, ϰ.map_mul, t _ h, mul_one]

theorem exists_rows {G : ArtinGalois.Z.Geo B.toZ false ∅} (D : ArtinGalois.Z.Lev G) (fin : (auxiliaryObject₂ G.K G.S).Finite) :
    ∃ (h : Op.IsNeat D.U) (σ : D.U →* Matrix (Fin G.nd) (Fin G.nd) D.R), (∀ u x, D.ρ u⁻¹ x = x ᵥ* σ u) ∧
      (∀ u i j, ∃ o : G.O, o = G.V u.1⁻¹ j i ∧ σ u i j = (D.κ u)⁻¹.val * algebraMap _ _ o) ∧ Op.Level.IsStd p ⟨D.U, h, σ⟩ (auxiliaryObject₂ G.K G.S ∩ Op.tame p G.K) D.κ⁻¹ := by
  have lev : ArtinGalois.Z.IsLevelK (auxiliaryObject₂ G.K G.S) D.U D.κ⁻¹ := by simpa only [ArtinGalois.Z.IsLevelK, Set.diff_empty, MonoidHom.inv_apply, inv_eq_one] using D.lev
  let σ : D.U →* Matrix (Fin G.nd) (Fin G.nd) D.R := ⟨⟨fun u => (D.ρ u⁻¹).toMatrix'ᵀ, by simp⟩, by simp [LinearMap.toMatrix'_mul]⟩
  have ⟨J, _, o, _, _, m, _⟩ := lev
  have int (u : D.U) := G.lat.2.1 u.1⁻¹ fun w => (o w).2.1 ((m _).1 u⁻¹.2 w)
  have e (u i j) : σ u i j = (D.κ u)⁻¹.val * algebraMap G.O _ ⟨_, int u j i⟩ := by simp [σ, D.coef u⁻¹ (.of fun i j => ⟨_, int u i j⟩) rfl]
  refine ⟨Op.isNeat_of_isLevel fin lev, σ, by simp [σ, vecMul_transpose], fun u i j => ⟨⟨_, int u j i⟩, rfl, e u i j⟩,
    isStd_of_level fin lev fun (u : D.U) t => show σ u = (D.κ u)⁻¹.val • 1 from ?_⟩
  have : G.V u.1⁻¹ = G.V 1 := by rw [← lat_tame G.lat u.1⁻¹, map_inv]; exact congrArg (G.V ·⁻¹) t.symm
  rw [← σ.map_one]; ext i j; rw [Matrix.smul_apply, e, e]; simp [this]

end ArtinSoluble.L.Fam.Source
