import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.TowerPoint
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.Frobenius
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.FrameShape
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.Separation
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.NullValueDependence
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreDisc.TensorTransport
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.ResidueDisc

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace C
variable {K₀ : IntermediateField ℚ ℂ} {n g l k : ℕ} [Fact l.Prime] {Φ : Raw K₀ n g} {z : Fin n → ℂ}

theorem reg_fld (hz : z ∈ Φ.T) {f} (hf : f ∈ RegK Φ K₀) : f ⟨z, hz⟩ ∈ Φ.fld z := by
  have hg : ∀ x ∈ insert (Φ.a z) (Set.range (Φ.y z)), x ∈ Φ.fld z := fun x hx =>
    (le_sup_right : _ ≤ Φ.fld z) (IntermediateField.subset_adjoin _ _ hx)
  have k0 : K₀ ≤ Φ.fld z := le_sup_left
  refine reg_le (A := (Φ.fld z).toSubring.comap (Pi.evalRingHom _ ⟨z, hz⟩)) (pol_ind (fun c hc => k0 (mem_localizedIntegers_one_iff.1 hc).1) fun i => hg _ (.inr ⟨i, rfl⟩))
    (hg _ (.inl rfl)) ((Φ.fld z).inv_mem (mul_mem (pow_mem (natCast_mem _ _) _) ?_)) ((Φ.fld z).inv_mem (natCast_mem _ _)) hf
  exact MvPolynomial.eval₂_mem (fun _ _ => k0 (mem_field_of_mem_localizedIntegers₂ (Subtype.prop _))) fun i => hg _ (.inr ⟨i, rfl⟩)

theorem comm (h : LG.Std Φ K₀ l) (hz : z ∈ Φ.T) (σ : ℂ →+* ℂ) {O : Set ℂ} (hO : ∀ c ∈ O, σ c = c) (hf : ∀ c ∈ Φ.fld z, σ c = c) {γ : Mx g ℤ_[l]}
    (hγ : Φ.Sends (fun F => σ (F z)) (fun F => F z) γ) {φ : Mx g ℤ} {a} (ha : Φ.P z * φ.map ((↑) : ℤ → ℂ) = a * Φ.P z) (t : Tup Φ z a O) :
    φ.map ((↑) : ℤ → ℤ_[l]) * γ = γ * φ.map (↑) := by
  obtain ⟨γ₀, χ, A⟩ := lemA h (pt_ev (RingHom.id ℂ) hz) (pt_ev σ hz) fun G hG => hf _ (reg_fld hz hG)
  obtain rfl := (A.uniq γ).1 hγ
  obtain ⟨e, s, H, h1, h2⟩ := t
  have ev : ∀ N m t i, MvPolynomial.eval (fun j => Φ.Y N m j z) (H t i) = fc Φ z (rq N (8 • m)) ^ e * frm Φ z (H t i) (Φ.P z *ᵥ rq N (8 • m)) := fun N m t i => by
    rw [frm, ← D.eval_smul (h1 t i).1]
    exact congrArg (MvPolynomial.eval · _) (funext fun j => Ψ_eq Φ j _ z)
  have fφ : ∀ N m j, Φ.Y N (φ *ᵥ m) j z = fc Φ z (rq N (8 • φ *ᵥ m)) * Φ.θ j z (a *ᵥ Φ.P z *ᵥ rq N (8 • m)) := fun N m j => by
    rw [mulVec_mulVec, ← ha, ← mulVec_mulVec, Raw.Y, Ψ_eq]
    congr 3
    funext i
    simp [rq, mulVec, dotProduct, Finset.sum_div, Finset.mul_sum, mul_div_assoc, mul_left_comm]
  have mi : ∀ N m t i j, MvPolynomial.eval (fun j => Φ.Y N m j z) (H t i) * Φ.Y N (φ *ᵥ m) j z =
      MvPolynomial.eval (fun j => Φ.Y N m j z) (H t j) * Φ.Y N (φ *ᵥ m) i z := fun N m t i j => by
    rw [ev, ev, fφ, fφ]
    linear_combination fc Φ z (rq N (8 • m)) ^ e * fc Φ z (rq N (8 • φ *ᵥ m)) * (h1 t i).2.2 j (Φ.P z *ᵥ rq N (8 • m))
  refine padicMatrix_ext_of_mod fun ν m m₂ k => ?_
  obtain ⟨m', hm⟩ := exists_isMulVecModPow ν γ m
  obtain ⟨c, hc⟩ := hγ ν m m' hm
  obtain ⟨t, i, nz⟩ := h2 (Φ.P z *ᵥ rq (l ^ ν) (8 • m))
  have sg : ∀ j, σ (MvPolynomial.eval (fun j => Φ.Y (l ^ ν) m j z) (H t j)) = c ^ e * MvPolynomial.eval (fun j => Φ.Y (l ^ ν) m' j z) (H t j) := fun j => by
    rw [MvPolynomial.map_eval, ← D.eval_smul (h1 t j).1, show MvPolynomial.map σ (H t j) = H t j from
      MvPolynomial.ext _ _ fun d => by rw [MvPolynomial.coeff_map, hO _ ((h1 t j).2.1 d)]]
    exact congrArg (MvPolynomial.eval · _) (funext hc)
  have n1 := (map_ne_zero σ).2 (ev _ m t i ▸ mul_ne_zero (pow_ne_zero e (exp_ne_zero _ : fc Φ z (rq (l ^ ν) (8 • m)) ≠ 0)) nz)
  rw [sg] at n1
  obtain ⟨o, ho⟩ := ((pt_ev (RingHom.id ℂ) hz).sep h ν (φ *ᵥ m')).1
  have n2 : Φ.Y (l ^ ν) (φ *ᵥ m') i z ≠ 0 := fun e0 => mul_ne_zero (right_ne_zero_of_mul n1) ho (by rw [RingHom.id_apply, mi, e0, mul_zero])
  have := (A.iff ν (φ *ᵥ m) (φ *ᵥ m')).1 ⟨σ (Φ.Y (l ^ ν) (φ *ᵥ m) i z) / Φ.Y (l ^ ν) (φ *ᵥ m') i z, fun j => by
    have a1 := congrArg σ (mi (l ^ ν) m t i j)
    rw [map_mul, map_mul, sg, sg] at a1
    rw [RingHom.id_apply, div_mul_eq_mul_div, eq_div_iff n2]
    exact mul_left_cancel₀ n1 (by linear_combination Φ.Y (l ^ ν) (φ *ᵥ m') i z * a1 - c ^ e * σ (Φ.Y (l ^ ν) (φ *ᵥ m) i z) * mi (l ^ ν) m' t i j)⟩
  have cst : ∀ v : Fin (g + g) → ℤ, (fun i => ((φ *ᵥ v) i : ZMod (l ^ ν))) = (φ.map ((↑) : ℤ → ℤ_[l])).map (PadicInt.toZModPow ν) *ᵥ fun i => (v i : ZMod (l ^ ν)) :=
    fun v => funext fun i => by simp [mulVec, dotProduct]
  rw [IsMulVecModPow, cst, cst, hm] at this
  rw [IsMulVecModPow, k, Matrix.map_mul, Matrix.map_mul, ← mulVec_mulVec, ← mulVec_mulVec, this]

theorem lefschetz_induction {S : Type} [Field S] [CharZero S] {e : TensorCoordinates₂ g k ℤ} (h : Lef Φ z e) (V : TensorCoordinates₂ g k S → Prop) (h0 : V 0) (ha : ∀ v w, V v → V w → V (v + w))
    (hs : ∀ (c : ℚ) v, V v → V ((c : S) • v)) (hg : ∀ (π : Fin k × Bool ≃ Fin (2 * k)) (φ : Fin k → Mx g ℤ), (∀ t, Hom Φ z z (φ t)) →
      V fun s => ∏ t, ((φ t).map ((↑) : ℤ → S) * StandardAlternatingMatrix₂ S g)ᵀ (s (π (t, false))) (s (π (t, true)))) : V fun s => e s := by
  have := Submodule.span_induction (p := fun w _ => V fun s => (w s : S)) (by
    rintro _ ⟨π, φ, k, rfl⟩
    convert hg π φ k using 2 with s
    simp [bil, Matrix.mul_apply, ← symplecticForm_map_intCast (S := S)]) (by convert h0 using 2; simp)
    (fun v w _ _ a b => by convert ha _ _ a b using 2; simp) (fun c v _ a => by convert hs c _ a using 2; simp) h
  simpa using this
end C
open C

theorem classStatement_of_moebius_of_velu (hD : FldRow) : ClsStmt := by
  intro K₀ n g Φ Z c l _ hS hF k z e ha he
  obtain ⟨K, fK, hK⟩ := hD K₀ n g Φ Z c l hS hF z ha
  have := ha.2
  have leg := ((preRow K₀ n g Φ Z c l hS hF).1.dom.2.2 z ha.1).2
  refine ⟨K ⊔ Φ.fld z, inferInstance, fun K' le => ⟨ha.1, le_sup_right.trans le, ?_, fun σ γ d hγ sim => ?_⟩⟩
  · refine lefschetz_induction he (fun v => ∀ s, (2 * Real.pi * I : ℂ) ^ k * slotwiseTensorAction (fun _ => Φ.per z) v s ∈ K') (fun s => by simp [slotwiseTensorAction])
      (fun v w a b s => by rw [LevelRing.Z.tensorProdAction_add, Pi.add_apply, mul_add]; exact add_mem (a s) (b s))
      (fun q v a s => by rw [LevelRing.Z.tensorProdAction_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]; exact mul_mem (SubfieldClass.ratCast_mem _ _) (a s)) fun π φ hφ s => ?_
    rw [LevelRing.Z.tensorPower_prod_pairs, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine prod_mem fun t _ => ?_
    obtain ⟨a, h⟩ := hφ t
    have e := congrArg transpose (LevelRing.Z.per_form leg (hF.per_unit ha.1) (φ t))
    rw [transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc] at e
    rw [e, transpose_apply, Matrix.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ AH.two_mul_pi_mul_I_ne_zero₂, ← symplecticForm_map_intCast, Matrix.mul_apply]
    exact sum_mem fun u _ => mul_mem ((le_sup_left.trans le) ((hK _ a h).2 _ _)) (intCast_mem _ _)
  have h : LG.Std Φ K₀ l := ⟨hF, le_rfl, hS.fin⟩
  have fx : ∀ x ∈ K', σ x = x := fun x hx => σ.commutes ⟨x, hx⟩
  let ι := algebraMap ℤ_[l] ℚ_[l]
  obtain ⟨γ₀, χ, A⟩ := lemA h (pt_ev (RingHom.id ℂ) ha.1) (pt_ev σ.toRingEquiv.toRingHom ha.1) fun G hG => fx _ ((le_sup_right.trans le) (reg_fld ha.1 hG))
  obtain rfl := (A.uniq γ).1 hγ
  have mp : ∀ d : ℤ_[l], (d • Φ.E.map ((↑) : ℤ → ℤ_[l])).map ι = ι d • StandardAlternatingMatrix₂ ℚ_[l] g := fun d => by
    rw [hS.E_eq, symplecticForm_map_intCast, ← LevelRing.Z.map_standardSymplectic ι]; ext; simp
  have s1 : (γ.map ι)ᵀ * StandardAlternatingMatrix₂ _ g * γ.map ι = ι χ • StandardAlternatingMatrix₂ _ g := by
    rw [← mp, ← A.sim, Matrix.map_mul, Matrix.map_mul, hS.E_eq, symplecticForm_map_intCast, LevelRing.Z.map_standardSymplectic, transpose_map]
  have s2 := (LevelRing.Z.mul_adj (A.uχ.map ι).ne_zero s1).2.2
  rw [← mp, ← A.sim, sim, mp] at s2
  have := lefschetz_induction he (fun v => slotwiseTensorAction (fun _ => γ.map ι) v = ι d ^ k • v) (by ext; simp [slotwiseTensorAction])
    (fun v w a b => by rw [LevelRing.Z.tensorProdAction_add, a, b, smul_add]) (fun q v a => by rw [LevelRing.Z.tensorProdAction_smul, a, smul_comm]) fun π φ hφ => by
    rw [LevelRing.Z.tensorPower_prod_pairs]
    funext s
    rw [Pi.smul_apply, smul_eq_mul, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    obtain ⟨a, k⟩ := hφ t
    have cm := congrArg (·.map ι) (comm h ha.1 σ.toRingEquiv.toRingHom (fun x hx => fx x ((le_sup_left.trans le) hx)) (fun x hx => fx x ((le_sup_right.trans le) hx)) hγ k (hK _ a k).1)
    simp only [Matrix.map_mul, show ((φ t).map ((↑) : ℤ → ℤ_[l])).map ι = (φ t).map (↑) from Matrix.ext fun _ _ => map_intCast ι _] at cm
    have := LevelRing.Z.pair_fix (P := 1) (N := (φ t).map (↑) * StandardAlternatingMatrix₂ _ g) (a := 1) s2 (by simp) cm
    simp only [Matrix.mul_one, Matrix.one_mul, transpose_one] at this
    rw [this]; rfl
  funext s
  have o := LevelRing.Z.tensorPower_smul_one (1 : ℤ_[l]) fun s => (e s : ℤ_[l])
  rw [one_smul, one_pow, one_smul] at o
  refine FaithfulSMul.algebraMap_injective ℤ_[l] ℚ_[l] ?_
  rw [Raw.act, Raw.act, o]
  simpa [slotwiseTensorAction, ι, -PadicInt.algebraMap_apply] using congrFun this s

theorem seedJoin_of : SeedJoin := by
  intro hC hF hD K₀ n g Φ Z c l _ hS hΦ k z e ha he
  obtain ⟨q, hq, j, y₀, s, y, d, γ, a0, g0, hy, s1, s2⟩ := hD K₀ n g Φ Z c l hS hΦ k
  have al : ∀ i : Option (Fin s), Alg Φ (i.elim z y) ∧ Lef Φ (i.elim z y) (i.elim e d) := fun i => by
    cases i with
    | none => exact ⟨ha, he⟩
    | some i => exact ⟨(hy i).1, (hy i).2.1⟩
  obtain ⟨K₁, f1, h1⟩ := hF K₀ n g Φ Z c l hS hΦ k _ _ _ al
  choose K fK hK using fun i => hC K₀ n g Φ Z c l hS hΦ k _ _ (al i).1 (al i).2
  have := a0.2
  refine ⟨(K₁ ⊔ Φ.fld y₀) ⊔ ⨆ i, K i, inferInstance, fun K' le _ => ?_⟩
  have cl := fun i => hK i K' ((le_iSup K i).trans (le_sup_right.trans le))
  exact ⟨cl none, q, hq, j, y₀, s, y, d, γ, a0.1, le_sup_right.trans (le_sup_left.trans le), g0, fun i => ⟨cl (some i), (hy i).2.2.2⟩, s1, s2,
    h1 K' (le_sup_left.trans (le_sup_left.trans le))⟩

end MumfordTateTateForms.LG.LevelRing
