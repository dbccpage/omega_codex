import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreClasses.DensityAtSeven

open Matrix
noncomputable section
namespace MumfordTateTateForms.LG.Sd
def nGq (a b c d e f g h : ZMod 3) : Prop := a + d ≠ 0 ∧ e + h ≠ 0 ∧ -(b * g - c * f) ^ 2 - (b * (h - e) + f * (a - d)) * (c * (e - h) + g * (d - a)) ≠ 0
instance (a b c d e f g h) : Decidable (nGq a b c d e f g h) := by unfold nGq; infer_instance
theorem n_fin : ∀ p q r s : ZMod 3, ¬(p = 0 ∧ q = 0) → ¬(r = 0 ∧ s = 0) → nGq 0 p 0 q (-q) 0 p 0 ∨ nGq r (-r) s (-s) s s (-r) (-r) ∨ nGq 0 p 0 q r (-r) s (-s) ∨
    nGq 0 (-q) 0 p r (-r) s (-s) ∨ nGq 0 p 0 q (-s) s r (-r) ∨ nGq 0 (-q) 0 p (-s) s r (-r) := by decide
abbrev nR : ℤ_[3] →+* ZMod 3 := PadicInt.toZMod
abbrev nC : ℤ_[3] →+* ℂ_[3] := (algebraMap ℚ_[3] ℂ_[3]).comp PadicInt.Coe.ringHom
theorem norm_padicInt_three_embedding (x : ℤ_[3]) : ‖nC x‖ = ‖x‖ := n_ext _
theorem residue_three_eq_zero_iff_norm_lt_one {x : ℤ_[3]} : nR x = 0 ↔ ‖nC x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, norm_padicInt_three_embedding]
theorem n_hyp3 {a : M2 ℤ_[3]} (t : nR a.trace ≠ 0) (d : nR a.det = 0) (d0 : a.det ≠ 0) : Hyp (a.map nC) := by
  obtain ⟨s, e⟩ := IsAlgClosed.exists_pow_nat_eq (nC a.trace ^ 2 - 4 * nC a.det) two_pos
  have q : (nC a.trace + s) / 2 * ((nC a.trace - s) / 2) = nC a.det := by linear_combination -e / 4
  refine ⟨(nC a.trace + s) / 2, (nC a.trace - s) / 2, (AddMonoidHom.map_trace nC a).symm.trans (by ring), (RingHom.map_det nC a).symm.trans q.symm,
    q ▸ norm_pos_iff.1 (norm_padicInt_three_embedding _ ▸ norm_pos_iff.2 d0), fun n n0 h => t (residue_three_eq_zero_iff_norm_lt_one.2 ?_)⟩
  have h1 := congrArg norm h
  rw [norm_pow, norm_pow, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) n0] at h1
  rw [residue_three_eq_zero_iff_norm_lt_one, ← q, norm_mul, h1] at d
  have l : ‖(nC a.trace - s) / 2‖ < 1 := by nlinarith [norm_nonneg ((nC a.trace - s) / 2)]
  convert n_lt (h1.trans_lt l) l using 2; ring
variable {k : ℕ}
abbrev nU (c : TensorCoordinates₂ 1 k ℚ_[3]) : TensorCoordinates₂ 1 k ℂ_[3] := fun s => algebraMap _ _ (c s)
theorem tensorPower_baseChange_three (a : M2 ℚ_[3]) (c : TensorCoordinates₂ 1 k ℚ_[3]) : tp (a.map (algebraMap _ ℂ_[3])) (nU c) = nU (tp a c) := funext fun s => by simp [tp, slotwiseTensorAction, nU]
theorem n_down (D : LegendreDensity) {W : Submodule ℚ_[3] (TensorCoordinates₂ 1 k ℚ_[3])} (H : Has W) {a b : M2 ℤ_[3]} (sa : Stab W (a.map (↑))) (sb : Stab W (b.map (↑)))
    (ha : nR a.det = 0 ∧ a.det ≠ 0) (hb : nR b.det = 0 ∧ b.det ≠ 0)
    (g : nGq (nR (a 0 0)) (nR (a 0 1)) (nR (a 1 0)) (nR (a 1 1)) (nR (b 0 0)) (nR (b 0 1)) (nR (b 1 0)) (nR (b 1 1))) : W = ⊤ := by
  have st : ∀ x : M2 ℤ_[3], Stab W (x.map (↑)) → Stab (Submodule.span ℂ_[3] (nU '' (W : Set (TensorCoordinates₂ 1 k ℚ_[3])))) (x.map nC) := fun x h c m =>
    (Submodule.span_le (p := Submodule.comap (tensorPowerLinearMap k (x.map nC)) (Submodule.span ℂ_[3] (nU '' (W : Set (TensorCoordinates₂ 1 k ℚ_[3])))))).2 (by
      rintro _ ⟨v, hv, rfl⟩
      exact Submodule.subset_span ⟨_, h v hv, (tensorPower_baseChange_three _ v).symm⟩) m
  obtain ⟨B, B0, hB⟩ := H
  have T := D ℂ_[3] k (Submodule.span ℂ_[3] (nU '' (W : Set (TensorCoordinates₂ 1 k ℚ_[3])))) _ _ ⟨B.map (algebraMap _ _), (RingHom.map_det _ B).symm.trans_ne ((map_ne_zero _).2 B0), fun c h =>
    Submodule.subset_span ⟨_, hB c h, (tensorPower_baseChange_three _ _).symm.trans (congrArg _ (funext fun s => map_intCast _ _))⟩⟩ (st a sa) (st b sb)
    (n_hyp3 (by rw [trace_fin_two, map_add]; exact g.1) ha.1 ha.2) (n_hyp3 (by rw [trace_fin_two, map_add]; exact g.2.1) hb.1 hb.2) (fun z => g.2.2 (by
      have : nC (a * b - b * a).det = 0 := by rw [RingHom.map_det, map_sub, map_mul, map_mul]; exact z
      rw [← (residue_three_eq_zero_iff_norm_lt_one (x := (a * b - b * a).det)).2 (by rw [this]; simp), det_fin_two]
      simp [mul_apply, Fin.sum_univ_two]; ring))
  by_contra n
  obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.2 n)
  have z : ∀ c ∈ Submodule.span ℂ_[3] (nU '' (W : Set (TensorCoordinates₂ 1 k ℚ_[3]))), c ⬝ᵥ nU (fun s => f (Pi.single s 1)) = 0 := fun c m => by
    induction m using Submodule.span_induction with
    | mem x h =>
      obtain ⟨v, hv, rfl⟩ := h
      have e : f v = 0 := hf hv
      rw [LinearMap.pi_apply_eq_sum_univ] at e
      have := congrArg (algebraMap ℚ_[3] ℂ_[3]) e
      rw [map_zero, map_sum] at this
      refine (Finset.sum_congr rfl fun s _ => ?_).trans this
      rw [smul_eq_mul, map_mul]
      exact congrArg (fun w => algebraMap ℚ_[3] ℂ_[3] (v s) * algebraMap ℚ_[3] ℂ_[3] (f w)) (funext fun j => by simp [Pi.single_apply, eq_comm])
    | zero => simp
    | add x y _ _ a b => rw [add_dotProduct, a, b, add_zero]
    | smul r x _ a => rw [smul_dotProduct, a, smul_zero]
  refine f0 (LinearMap.pi_ext' fun s => LinearMap.ext_ring ?_)
  simpa [nU] using z (Pi.single s 1) (T ▸ Submodule.mem_top)
theorem n_ker {g : M2 ℤ} {γ : M2 ℤ_[3]} {m} (h : Ker 3 g m) (u : IsUnit γ) {x : M2 ℤ_[3]} (e : x = γ * g.map (↑)) :
    (nR x.det = 0 ∧ x.det ≠ 0) ∧ x.map nR ≠ 0 ∧ ∀ i, nR (x i 0) * m 0 + nR (x i 1) * m 1 = 0 := by
  have d : x.det = γ.det * 3 := by rw [e, det_mul, ← Int.cast_det, h.1]; simp
  have r : x.map nR = γ.map nR * g.map (↑) := by rw [e, Matrix.map_mul]; congr 1; ext; simp
  refine ⟨⟨by rw [d, map_mul, map_ofNat]; exact mul_zero _, d ▸ mul_ne_zero ((isUnit_iff_isUnit_det γ).1 u).ne_zero (by norm_num)⟩, fun z => ?_, fun i => ?_⟩
  · have g0 : g.map ((↑) : ℤ → ZMod 3) = 0 := (u.map nR.mapMatrix).mul_right_eq_zero.1 (r.symm.trans z)
    have v : ∀ a b, (3 : ℤ) ∣ g a b := fun a b => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 (congrFun (congrFun g0 a) b)
    have := dvd_sub (mul_dvd_mul (v 0 0) (v 1 1)) (mul_dvd_mul (v 0 1) (v 1 0))
    rw [← det_fin_two, h.1] at this; norm_num at this
  · have v : ∀ a, (g a 0 * m 0 + g a 1 * m 1 : ZMod 3) = 0 := fun a => by
      simpa [mulVec, dotProduct, Fin.sum_univ_two] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 (h.2 a)
    have w : ∀ b, nR (x i b) = nR (γ i 0) * g 0 b + nR (γ i 1) * g 1 b := fun b => by simp [e, mul_apply, Fin.sum_univ_two]
    rw [w, w]; linear_combination nR (γ i 0) * v 0 + nR (γ i 1) * v 1
theorem densityAtThree_of_density (D : LegendreDensity) : DensityAtThree := fun k W H i h => by
  obtain ⟨g, γ, a, b, sx⟩ := h ![1, 0] fun q => by simpa using q 0
  obtain ⟨g', γ', a', b', sy⟩ := h ![1, 1] fun q => by simpa using q 0
  obtain ⟨dx, x0, kx⟩ := n_ker a b rfl
  obtain ⟨dy, y0, ky⟩ := n_ker a' b' rfl
  generalize γ * g.map ((↑) : ℤ → ℤ_[3]) = x at *
  generalize γ' * g'.map ((↑) : ℤ → ℤ_[3]) = y at *
  have kx : ∀ i, nR (x i 0) = 0 := fun i => by simpa using kx i
  have ky : ∀ i, nR (y i 1) = -nR (y i 0) := fun i => by rw [eq_neg_iff_add_eq_zero, add_comm]; simpa using ky i
  have m : ∀ a b c d : ℚ_[3], !![0, -1; 1, 0] * !![a, b; c, d] = !![-c, -d; a, b] ∧ !![0, -1; 1, 0] * !![a, b; c, d] * !![0, -1; 1, 0] = !![-d, c; b, -a] :=
    fun a b c d => by simp
  have L : ∀ {z : M2 ℤ_[3]}, Stab W (z.map (↑)) → Stab W ((!![-z 1 0, -z 1 1; z 0 0, z 0 1] : M2 ℤ_[3]).map (↑)) ∧
      Stab W ((!![-z 1 1, z 1 0; z 0 1, -z 0 0] : M2 ℤ_[3]).map (↑)) := fun {z} s => by
    rw [eta_fin_two (z.map ((↑) : ℤ_[3] → ℚ_[3]))] at s
    constructor
    · convert i.nmul s using 1
      rw [(m _ _ _ _).1]; exact eta_fin_two _
    · convert (i.nmul s).nmul i using 1
      rw [(m _ _ _ _).2]; exact eta_fin_two _
  have E : ∀ z : M2 ℤ_[3], (!![-z 1 0, -z 1 1; z 0 0, z 0 1] : M2 ℤ_[3]).det = z.det ∧ (!![-z 1 1, z 1 0; z 0 1, -z 0 0] : M2 ℤ_[3]).det = z.det := fun z => by
    constructor <;> rw [det_fin_two_of, det_fin_two] <;> ring
  rcases n_fin (nR (x 0 1)) (nR (x 1 1)) (nR (y 0 0)) (nR (y 1 0))
    (fun q => x0 (by ext u v; fin_cases u <;> fin_cases v <;> simp [kx, q.1, q.2])) (fun q => y0 (by ext u v; fin_cases u <;> fin_cases v <;> simp [ky, q.1, q.2]))
    with q | q | q | q | q | q
  · exact n_down D H sx (L sx).2 dx ((E x).2 ▸ dx) (by simpa [kx] using q)
  · exact n_down D H sy (L sy).2 dy ((E y).2 ▸ dy) (by simpa [ky] using q)
  · exact n_down D H sx sy dx dy (by simpa [kx, ky] using q)
  · exact n_down D H (L sx).1 sy ((E x).1 ▸ dx) dy (by simpa [kx, ky] using q)
  · exact n_down D H sx (L sy).1 dx ((E y).1 ▸ dy) (by simpa [kx, ky] using q)
  · exact n_down D H (L sx).1 (L sy).1 ((E x).1 ▸ dx) ((E y).1 ▸ dy) (by simpa [kx, ky] using q)

end MumfordTateTateForms.LG.Sd
