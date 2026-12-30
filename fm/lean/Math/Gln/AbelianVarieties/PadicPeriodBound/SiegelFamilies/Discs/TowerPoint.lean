import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Parts.Rows
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.Generic
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.GaloisFromTowers

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.C
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} [Fact l.Prime] {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {F : Type} [Field F]

variable (Φ K l) in
def IsTowerPoint (s : Fn n → F) : Prop := ∀ ν, ∃ ψ : LG.LevelRing Φ K (l ^ ν) →+* F, ∀ f (G : Fn n), (∀ τ : Φ.T, f.1 τ = G τ) → ψ f = s G
variable (Φ K) in
def Same (s s' : Fn n → F) : Prop := ∀ G : Fn n, (fun τ : Φ.T => G τ) ∈ RegK Φ K → s G = s' G
def zt (n N : ℕ) : Fn n := fun _ => ee (1 / N)
def IsMulVecModPow (ν : ℕ) (γ : Mx g ℤ_[l]) (m m' : Fin (g + g) → ℤ) : Prop :=
  (fun i => (m' i : ZMod (l ^ ν))) = γ.map (PadicInt.toZModPow ν) *ᵥ fun i => (m i : ZMod (l ^ ν))
variable (Φ) in
structure TowerPointData (s' s : Fn n → F) (γ : Mx g ℤ_[l]) (χ : ℤ_[l]) : Prop where
  uχ : IsUnit χ
  uγ : IsUnit γ
  sim : γᵀ * Φ.E.map (↑) * γ = χ • Φ.E.map (↑)
  ze : ∀ ν, s' (zt n (l ^ ν)) = s (zt n (l ^ ν)) ^ (PadicInt.toZModPow ν χ).val
  iff : ∀ ν m m', (∃ c, ∀ i, s' (Φ.Y (l ^ ν) m i) = c * s (Φ.Y (l ^ ν) m' i)) ↔ IsMulVecModPow ν γ m m'
  root : ∀ ν m m', IsMulVecModPow ν γ m m' → ∃ e : ℕ, ∀ i, s' (Φ.Y (l ^ ν) m i) = s (zt n (l ^ ν)) ^ e * s (Φ.Y (l ^ ν) m' i)
  uniq : ∀ γ', Φ.Sends s' s γ' ↔ γ' = γ

instance nz (ν : ℕ) : NeZero (l ^ ν) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
theorem exists_isMulVecModPow (ν) (γ : Mx g ℤ_[l]) (m) : ∃ m', IsMulVecModPow ν γ m m' :=
  ⟨fun i => (((γ.map (PadicInt.toZModPow ν) *ᵥ fun i => (m i : ZMod (l ^ ν))) i).val : ℤ), funext fun i => by rw [Int.cast_natCast, ZMod.natCast_zmod_val]⟩
theorem padicMatrix_ext_of_mod {γ γ' : Mx g ℤ_[l]} (h : ∀ ν m m', IsMulVecModPow ν γ m m' → IsMulVecModPow ν γ' m m') : γ = γ' :=
  Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun ν => congr_fun₂ (zmod_matrix_eq_of_mulVec_imp _ _ (h ν)) i j
theorem sends_mul {s t u : Fn n → F} {γ δ : Mx g ℤ_[l]} (h : Φ.Sends s t γ) (k : Φ.Sends t u δ) : Φ.Sends s u (δ * γ) := fun ν m m' e => by
  obtain ⟨m₁, h1⟩ := exists_isMulVecModPow ν γ m
  obtain ⟨c, hc⟩ := h ν m m₁ h1
  obtain ⟨d, hd⟩ := k ν m₁ m' (by rw [e, h1, mulVec_mulVec, Matrix.map_mul])
  exact ⟨c * d, fun i => by rw [hc, hd, mul_assoc]⟩
theorem pt_ev (j : ℂ →+* F) {z} (hz : z ∈ Φ.T) : IsTowerPoint l Φ K fun G => j (G z) := fun _ =>
  ⟨(j.comp (Pi.evalRingHom _ ⟨z, hz⟩)).comp (Subring.subtype _), fun _ _ e => congrArg j (e ⟨z, hz⟩)⟩
theorem IsTowerPoint.map {F' : Type} [Field F'] {s : Fn n → F} (h : IsTowerPoint l Φ K s) (j : F →+* F') : IsTowerPoint l Φ K fun G => j (s G) := fun ν =>
  (h ν).elim fun ψ e => ⟨j.comp ψ, fun f G k => congrArg j (e f G k)⟩
theorem IsTowerPoint.tow {s : Fn n → F} (h : IsTowerPoint l Φ K s) {ν} (X : Tow Φ K (l ^ ν)) (e : X.S = LG.LevelRing Φ K (l ^ ν)) : ∃ ψ : X.S →+* F,
    (∀ f, ψ f = s (ext Φ f)) ∧ (∀ m i, s (Φ.Y (l ^ ν) m i) = ψ ⟨_, X.fibreDerivative_mem m i 0⟩) ∧ s (zt n (l ^ ν)) = ψ ⟨_, X.rootOfUnity_mem₃⟩ := by
  obtain ⟨ψ, k⟩ := h ν
  exact ⟨ψ.comp (Subring.inclusion e.le), fun f => k _ _ fun τ => (ext_apply _ τ).symm,
    fun m i => (k _ _ fun τ => congrFun (thetaJet_zero m i) τ).symm, (k _ _ fun τ => rfl).symm⟩
theorem IsTowerPoint.towerPoint_zeta_succ_pow {s : Fn n → F} (h : IsTowerPoint l Φ K s) (ν) : s (zt n (l ^ (ν + 1))) ^ l = s (zt n (l ^ ν)) := by
  obtain ⟨ψ, k⟩ := h (ν + 1)
  rw [← k ⟨_, rootOfUnity_mem_levelRing Φ K _⟩ _ fun _ => rfl, ← map_pow]
  refine k _ _ fun τ => ?_
  have := congrFun (rootOfUnity_mul_level_pow (Φ := Φ) (N := l ^ ν) (Fact.out : l.Prime).ne_zero) τ
  rwa [← pow_succ'] at this
theorem IsTowerPoint.prim [CharZero F] {s : Fn n → F} (h : IsTowerPoint l Φ K s) (ν) : IsPrimitiveRoot (s (zt n (l ^ ν))) (l ^ ν) := by
  obtain ⟨ψ, k⟩ := h ν
  have p : IsPrimitiveRoot (ee (1 / (l ^ ν : ℕ))) (l ^ ν) := by
    convert Complex.isPrimitiveRoot_exp _ (NeZero.ne (l ^ ν)) using 1
    rw [ee]; congr 1; push_cast; ring
  have z : Polynomial.aeval (⟨_, rootOfUnity_mem_levelRing Φ K (l ^ ν)⟩ : LG.LevelRing Φ K (l ^ ν)) (Polynomial.cyclotomic (l ^ ν) ℤ) = 0 := Subtype.ext (funext fun τ => by
    have := Polynomial.aeval_algHom_apply (((Pi.evalRingHom _ τ).comp (LG.LevelRing Φ K (l ^ ν)).subtype).toIntAlgHom) ⟨_, rootOfUnity_mem_levelRing Φ K (l ^ ν)⟩ (Polynomial.cyclotomic (l ^ ν) ℤ)
    refine this.symm.trans ?_
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact p.isRoot_cyclotomic (NeZero.pos _))
  rw [← k ⟨_, rootOfUnity_mem_levelRing Φ K _⟩ _ fun _ => rfl, ← Polynomial.isRoot_cyclotomic_iff]
  have := (Polynomial.aeval_algHom_apply ψ.toIntAlgHom _ _).trans ((congrArg _ z).trans (map_zero _))
  rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic] at this

variable (h : LG.Std Φ K l)
include h
theorem IsTowerPoint.sep {s : Fn n → F} (p : IsTowerPoint l Φ K s) (ν m) : (∃ i, s (Φ.Y (l ^ ν) m i) ≠ 0) ∧
    ∀ m' c, (∀ i, s (Φ.Y (l ^ ν) m i) = c * s (Φ.Y (l ^ ν) m' i)) → ∀ a, (m a : ZMod (l ^ ν)) = m' a := by
  obtain ⟨X, e⟩ := tow_gen h ν
  obtain ⟨ψ, -, k, -⟩ := p.tow X e
  simpa only [k] using (X.sep F ψ).2.2 m
theorem level {s s' : Fn n → F} (p : IsTowerPoint l Φ K s) (p' : IsTowerPoint l Φ K s') (e : Same Φ K s' s) (ν) : ∃ (A : Mx g (ZMod (l ^ ν))) (c : ZMod (l ^ ν)),
    IsUnit c ∧ Aᵀ * Φ.E.map (↑) * A = c • Φ.E.map (↑) ∧ s' (zt n (l ^ ν)) = s (zt n (l ^ ν)) ^ c.val ∧
    ∀ m m' : Fin (g + g) → ℤ, (fun i => (m' i : ZMod (l ^ ν))) = A *ᵥ (fun i => (m i : ZMod (l ^ ν))) →
      ∃ e : ℕ, ∀ i, s' (Φ.Y (l ^ ν) m i) = s (zt n (l ^ ν)) ^ e * s (Φ.Y (l ^ ν) m' i) := by
  obtain ⟨X, eX⟩ := tow_gen h ν
  obtain ⟨ψ, a, b, c⟩ := p.tow X eX
  obtain ⟨ψ', a', b', c'⟩ := p'.tow X eX
  obtain ⟨σ, hσ, k⟩ := (X.sep F ψ).2.1 ψ' fun f hf => by rw [a, a']; exact e _ (by simpa only [ext_apply] using hf)
  refine ⟨X.r ⟨σ, hσ⟩, X.χ ⟨σ, hσ⟩, (Group.isUnit _).map _, X.r_E _, by rw [c, c', k, ← map_pow, ← X.character_rootOfUnity], fun m m' hm => ?_⟩
  obtain ⟨e, he⟩ := X.law ⟨σ, hσ⟩ m m' hm
  exact ⟨e, fun i => by rw [b, b', c, k, ← map_pow, ← map_mul, ← he]⟩

theorem lemA [CharZero F] {s s' : Fn n → F} (p : IsTowerPoint l Φ K s) (p' : IsTowerPoint l Φ K s') (e : Same Φ K s' s) : ∃ (γ : Mx g ℤ_[l]) (χ : _), TowerPointData Φ s' s γ χ := by
  have l0 := (Fact.out : l.Prime).ne_zero
  choose A c uc sim ze root using level h p p' e
  have hA : ∀ ν (m m' : Fin (g + g) → ℤ), (∃ c, ∀ i, s' (Φ.Y (l ^ ν) m i) = c * s (Φ.Y (l ^ ν) m' i)) ↔
      (fun i => (m' i : ZMod (l ^ ν))) = A ν *ᵥ (fun i => (m i : ZMod (l ^ ν))) := fun ν m m' => by
    refine ⟨fun ⟨d, hd⟩ => ?_, fun k => (root ν m m' k).elim fun _ k => ⟨_, k⟩⟩
    have k : (fun i => ((((A ν *ᵥ fun i => (m i : ZMod (l ^ ν))) i).val : ℤ) : ZMod (l ^ ν))) = A ν *ᵥ fun i => (m i : ZMod (l ^ ν)) :=
      funext fun i => by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    obtain ⟨u, hu⟩ := root ν m _ k
    have z := pow_ne_zero u ((p.prim ν).ne_zero (NeZero.ne _))
    rw [← k]
    exact funext fun a => ((p.sep h ν _).2 m' (_⁻¹ * d) (fun i => by rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ z, ← hu, hd]) a).symm
  have hc : ∀ i j ν, ZMod.castHom (pow_dvd_pow l ν.le_succ) (ZMod (l ^ ν)) (A (ν + 1) i j) = A ν i j := by
    intro i j ν
    let e : Fin (g + g) → ℤ := fun k => if k = j then 1 else 0
    let w : Fin (g + g) → ZMod (l ^ (ν + 1)) := A (ν + 1) *ᵥ (fun k => (e k : ZMod (l ^ (ν + 1))))
    let m' : Fin (g + g) → ℤ := fun k => ((w k).val : ℤ)
    have h1 : (fun k => (((l : ℤ) * m' k : ℤ) : ZMod (l ^ (ν + 1)))) = A (ν + 1) *ᵥ (fun k => (((l : ℤ) * e k : ℤ) : ZMod (l ^ (ν + 1)))) := by
      have e1 : (fun k => (((l : ℤ) * e k : ℤ) : ZMod (l ^ (ν + 1)))) = (l : ZMod (l ^ (ν + 1))) • (fun k => (e k : ZMod (l ^ (ν + 1)))) := by
        funext k
        simp
      rw [e1, Matrix.mulVec_smul]
      funext k
      simp [m', w]
    have h2 := (hA (ν + 1) (fun k => (l : ℤ) * e k) (fun k => (l : ℤ) * m' k)).2 h1
    simp only [torsionThetaValue_pow_succ_mul l0] at h2
    have h3 := congr_fun ((hA ν e m').1 h2) i
    simp only [m', w, e, Int.cast_natCast] at h3
    rw [ZMod.castHom_apply, ← ZMod.natCast_val]
    simpa [Matrix.mulVec, dotProduct, Int.cast_ite] using h3
  choose γ hγ using fun i j => zmod_lim (fun ν => A ν i j) (hc i j)
  have hγA : ∀ ν, (Matrix.of γ).map (PadicInt.toZModPow ν) = A ν := fun ν => Matrix.ext fun i j => hγ i j ν
  obtain ⟨χ, hχ⟩ := zmod_lim c fun ν => by
    have := ze ν
    rw [← p'.towerPoint_zeta_succ_pow, ze, ← pow_mul, mul_comm, pow_mul, p.towerPoint_zeta_succ_pow, ((p.prim ν).isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← (p.prim ν).eq_orderOf] at this
    rw [ZMod.castHom_apply, ← ZMod.natCast_val, (ZMod.natCast_eq_natCast_iff _ _ _).2 this, ZMod.natCast_zmod_val]
  have uχ : IsUnit χ := by
    by_contra z
    have : χ ∈ RingHom.ker (PadicInt.toZModPow 1) := by
      rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p]; exact z
    haveI i1 : Fact (1 < l ^ 1) := ⟨by simpa using (Fact.out : l.Prime).one_lt⟩
    exact (uc 1).ne_zero (hχ 1 ▸ this)
  have S : (of γ)ᵀ * Φ.E.map (↑) * of γ = χ • Φ.E.map ((↑) : ℤ → ℤ_[l]) := Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun ν => by
    simpa [Matrix.mul_apply, hγ, hχ] using congr_fun₂ (sim ν) i j
  have I : ∀ ν m m', _ ↔ IsMulVecModPow ν (of γ) m m' := fun ν m m' => (hA ν m m').trans (by rw [IsMulVecModPow, hγA])
  refine ⟨of γ, χ, uχ, ?_, S, fun ν => by rw [hχ, ze], I, fun ν m m' k => root ν m m' (hγA ν ▸ k),
    fun γ' => ⟨fun k => padicMatrix_ext_of_mod fun ν m m' a => (I ν m m').1 (k ν m m' a), fun k ν m m' a => (I ν m m').2 (k ▸ a)⟩⟩
  obtain ⟨τ, hτ⟩ := h.fam.dom.2.1.nonempty
  obtain ⟨Θ, -, hE, -⟩ := h.fam.klein τ hτ
  have u := (isUnit_iff_isUnit_det _).1 ((hE ▸ Θ.unit).map (Int.castRingHom ℤ_[l]).mapMatrix)
  have d := congrArg det S
  rw [det_mul, det_smul] at d
  exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right (d ▸ (uχ.pow _).mul u))
theorem sends_one [CharZero F] {s : Fn n → F} (p : IsTowerPoint l Φ K s) : Φ.Sends s s (1 : Mx g ℤ_[l]) := by
  obtain ⟨γ, χ, a⟩ := lemA h p p fun _ _ => rfl
  refine (a.uniq 1).2 (padicMatrix_ext_of_mod fun ν m m' k => ?_)
  rw [IsMulVecModPow, k, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  exact (a.iff ν m m).1 ⟨1, fun _ => (one_mul _).symm⟩
omit h in
theorem TowerPointData.one [CharZero F] {s s' : Fn n → F} {γ : Mx g ℤ_[l]} {χ} (a : TowerPointData Φ s' s γ χ) (p : IsTowerPoint l Φ K s) (e : ∀ ν, s' (zt n (l ^ ν)) = s (zt n (l ^ ν))) : χ = 1 :=
  PadicInt.ext_of_toZModPow.1 fun ν => by
    have := a.ze ν
    rw [e, ← pow_one (s _), ← pow_mul, one_mul, ((p.prim ν).isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← (p.prim ν).eq_orderOf] at this
    rw [map_one, ← Nat.cast_one, (ZMod.natCast_eq_natCast_iff _ _ _).2 this, ZMod.natCast_zmod_val]

end MumfordTateTateForms.LG.LevelRing.C
