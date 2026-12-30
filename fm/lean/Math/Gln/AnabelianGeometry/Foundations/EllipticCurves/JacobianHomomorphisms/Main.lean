import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.PicardMap
import Gln.AnabelianGeometry.Foundations.EllipticCurves.JacobianHomomorphisms.PrimaryTorsionStatement
noncomputable section
open Classical
namespace PadicSections.G.JacobianHomomorphismConclusion
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.JacobianPrimaryTorsionStatement

theorem b2_main (hZE : H.FrobeniusPointsStatement) (hSM : H.PadicMatrixUniformBound) (hTB : PadicSections.G.ArtinSchreierPicard.PicardTorsionBasisExists) (hTM : PadicSections.G.ArtinSchreierPicard.TM) (hEQ : PrimaryTorsionContainsPrufer) : B2 := by
  intro l p f κ F _ _ _ a ε s hX hp hpl hf hSs hFo
  haveI : Fact p.Prime := ⟨hp⟩
  have hX' := hX
  obtain ⟨hl, hch, hac, hFb, -, hFF, -, -, -⟩ := hX'
  haveI := hac
  haveI := hch
  have hp0 : (p : κ) ≠ 0 := by
    intro h
    have h1 : l ∣ p := (CharP.cast_eq_zero_iff κ l p).1 h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hl hp).1 h1).symm
  obtain ⟨T⟩ := hTB p κ F (Or.inr hFb) hFF hp0
  obtain ⟨M, hM, -⟩ := (hTM p κ F T).1 T.w ((Pic.push s).comp T.b) (fun v hv => by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply]; rw [(T.ker v).2 hv, map_zero])
  have hM' : ∀ v, Pic.push s (T.b v) = T.b (M.mulVec v) := fun v => hM v
  have hMint : ∀ i j, ‖M i j‖ ≤ 1 := by
    intro i j
    have h0 : T.b (Pi.single j 1) = 0 := (T.ker _).2 (fun k => by
      by_cases hk : k = j
      · subst hk; simp
      · simp [Pi.single_apply, hk])
    have h1 := hM' (Pi.single j 1)
    rw [h0, map_zero] at h1
    have h2 := (T.ker _).1 h1.symm i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h2
  set k0 : ℤ := ((ε : ℤ) * l) ^ f with hk0
  let M' : Matrix (Fin T.w) (Fin T.w) ℤ_[p] := fun i j => mkZ (M i j) (hMint i j)
  let A : Matrix (Fin T.w) (Fin T.w) ℤ_[p] := M' - (k0 : ℤ_[p]) • 1
  have hA : ∀ i j, ((A i j : ℤ_[p]) : ℚ_[p]) = M i j - (k0 : ℚ_[p]) * (1 : Matrix (Fin T.w) (Fin T.w) ℚ_[p]) i j := by
    intro i j
    change (((mkZ (M i j) (hMint i j)) - (k0 : ℤ_[p]) * (1 : Matrix (Fin T.w) (Fin T.w) ℤ_[p]) i j : ℤ_[p]) : ℚ_[p]) = _
    rw [PadicInt.coe_sub, PadicInt.coe_mul, coe_mkZ, PadicInt.coe_intCast, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hAmap : A.map PadicInt.Coe.ringHom = M - (k0 : ℚ_[p]) • 1 := by
    ext i j; rw [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; exact hA i j
  obtain ⟨c, hc⟩ := hSM p T.w A
  refine ⟨c, fun x n hxn hpu => ?_⟩
  obtain ⟨v, hv⟩ := T.rng x n hxn
  have hpv : ∀ i, ‖(p : ℚ_[p]) ^ n * v i‖ ≤ 1 := by
    have h0 : T.b ((p ^ n : ℕ) • v) = 0 := by rw [map_nsmul, hv, hxn]
    have h := (T.ker _).1 h0
    intro i; simpa [nsmul_eq_mul] using h i
  let X : Fin T.w → ℤ_[p] := fun i => mkZ _ (hpv i)
  have hyp : ∀ r : Fin T.w → ℤ_[p], Matrix.vecMul r A = 0 → (p : ℤ_[p]) ^ n ∣ r ⬝ᵥ X := by
    intro r hr
    obtain ⟨e, he⟩ := hEQ p κ a hFb hp0 hSs.1
    let lin : (Fin T.w → ℚ_[p]) →+ ℚ_[p] :=
      { toFun := fun v' => ∑ i, (r i : ℚ_[p]) * v' i
        map_zero' := by simp
        map_add' := by intro v1 v2; simp [mul_add, Finset.sum_add_distrib] }
    let ψ : (Fin T.w → ℚ_[p]) →+ Pt a := e.comp lin
    have hψ : ∀ v', ψ v' = e (∑ i, (r i : ℚ_[p]) * v' i) := fun v' => rfl
    have hψ0 : ∀ v', (∀ i, ‖v' i‖ ≤ 1) → ψ v' = 0 := fun v' h => by rw [hψ]; exact (he _).2 (int_of_sum r v' h)
    have hψwd : ∀ v1 v2, T.b v1 = T.b v2 → ψ v1 = ψ v2 := by
      intro v1 v2 h
      have h1 : T.b (v1 - v2) = 0 := by rw [map_sub, h, sub_self]
      have h2 := hψ0 _ ((T.ker _).1 h1)
      rwa [map_sub, sub_eq_zero] at h2
    have hpick : ∀ y : AddCommGroup.primaryComponent (Pic κ F) p, ∃ v', T.b v' = y.1 := by
      intro y
      obtain ⟨k, hk⟩ := y.2
      exact T.rng y.1 k hk
    let φ : AddCommGroup.primaryComponent (Pic κ F) p →+ Pt a :=
      { toFun := fun y => ψ (hpick y).choose
        map_zero' := by
          have h := hψwd (hpick 0).choose 0 (by rw [(hpick 0).choose_spec, map_zero]; rfl)
          rw [h, map_zero]
        map_add' := by
          intro y1 y2
          rw [← map_add]
          apply hψwd
          rw [map_add, (hpick _).choose_spec, (hpick _).choose_spec, (hpick _).choose_spec]; rfl }
    have hφ : ∀ y v', T.b v' = y.1 → φ y = ψ v' := fun y v' h => hψwd _ _ ((hpick y).choose_spec.trans h.symm)
    have hrM : ∀ j, ∑ i, (r i : ℚ_[p]) * M i j = (k0 : ℚ_[p]) * r j := by
      intro j
      have h := congrFun hr j
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h
      have h' := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) h
      simp only [PadicInt.coe_sum, PadicInt.coe_mul, PadicInt.coe_zero, hA, Matrix.one_apply, mul_sub, mul_ite,
        mul_one, mul_zero, Finset.sum_sub_distrib] at h'
      rw [Finset.sum_ite_eq'] at h'
      simp only [Finset.mem_univ, if_true] at h'
      linear_combination h'
    have heq : ∀ x' y : AddCommGroup.primaryComponent (Pic κ F) p, y.1 = Pic.push s x'.1 →
        φ y = k0 • φ x' := by
      intro x' y hy
      obtain ⟨v', hv'⟩ := hpick x'
      rw [hφ x' v' hv', hφ y (M.mulVec v') (by rw [hy, ← hv']; exact (hM' v').symm), hψ, hψ]
      have hs : ∑ i, (r i : ℚ_[p]) * (M.mulVec v') i = (k0 : ℚ_[p]) * ∑ i, (r i : ℚ_[p]) * v' i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show ∑ i, (r i : ℚ_[p]) * (M i j * v' j) = (∑ i, (r i : ℚ_[p]) * M i j) * v' j by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring, hrM j]
        ring
      rw [hs, ← zsmul_eq_mul, map_zsmul]
    obtain ⟨u, hu⟩ := hZE l p f n κ F a ε s φ hX hpl hf hSs hFo heq
    have hxmem : x ∈ AddCommGroup.primaryComponent (Pic κ F) p := by
      exact ⟨n, hxn⟩
    have h2 := hu ⟨x, hxmem⟩ (Subtype.ext (by simpa using hxn))
    have h3 : ψ v = 0 := by rw [← hφ ⟨x, hxmem⟩ v hv, h2]; exact hpu u
    rw [hψ] at h3
    have h4 := (he _).1 h3
    refine ⟨mkZ _ h4, PadicInt.ext ?_⟩
    simp only [dotProduct, PadicInt.coe_sum, PadicInt.coe_mul, coe_mkZ, X, PadicInt.coe_pow, PadicInt.coe_natCast,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨Y, Z, hYZ⟩ := hc n X hyp
  have hpn : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  let yv : Fin T.w → ℚ_[p] := fun i => ((p : ℚ_[p]) ^ n)⁻¹ * (Y i : ℚ_[p])
  refine ⟨T.b yv, ?_, ?_⟩
  · have hi : ∀ i, (p : ℚ_[p]) ^ c * ((p : ℚ_[p]) ^ n * v i) =
        ∑ j, (M i j - (k0 : ℚ_[p]) * (1 : Matrix (Fin T.w) (Fin T.w) ℚ_[p]) i j) * (Y j : ℚ_[p]) + (p : ℚ_[p]) ^ n * Z i := by
      intro i
      have h := congrArg (fun z : Fin T.w → ℤ_[p] => ((z i : ℤ_[p]) : ℚ_[p])) hYZ
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow,
        PadicInt.coe_natCast, X, coe_mkZ, Matrix.mulVec, dotProduct, PadicInt.coe_sum, hA] at h
      exact h
    have hdiff : ∀ i, ‖((p ^ c : ℕ) • v - (M.mulVec yv - k0 • yv)) i‖ ≤ 1 := by
      intro i
      have hsum : ∑ j, (M i j - (k0 : ℚ_[p]) * (1 : Matrix (Fin T.w) (Fin T.w) ℚ_[p]) i j) * (Y j : ℚ_[p]) =
          (p : ℚ_[p]) ^ n * (∑ j, M i j * yv j - (k0 : ℚ_[p]) * yv i) := by
        simp only [sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, if_true, yv, mul_sub, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by field_simp
        · field_simp
      have e1 : ((p ^ c : ℕ) • v - (M.mulVec yv - k0 • yv)) i = (Z i : ℚ_[p]) := by
        rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, zsmul_eq_mul]
        simp only [Matrix.mulVec, dotProduct]
        apply mul_left_cancel₀ hpn
        have h := hi i
        rw [hsum] at h
        push_cast at h ⊢
        linear_combination h
      rw [e1, ← PadicInt.norm_def]; exact PadicInt.norm_le_one _
    have h5 : T.b ((p ^ c : ℕ) • v - (M.mulVec yv - k0 • yv)) = 0 := (T.ker _).2 hdiff
    rw [map_sub, map_sub, map_nsmul, map_zsmul, hv, ← hM', sub_eq_zero] at h5
    exact h5
  · rw [← map_nsmul]
    apply (T.ker _).2
    intro i
    have e1 : ((p ^ n : ℕ) • yv) i = (Y i : ℚ_[p]) := by
      simp only [Pi.smul_apply, nsmul_eq_mul, yv, Nat.cast_pow]; field_simp
    rw [e1, ← PadicInt.norm_def]; exact PadicInt.norm_le_one _

end PadicSections.G.JacobianHomomorphismConclusion
namespace PadicSections.G.LocalCurveModels
theorem B2_of (hZE : H.FrobeniusPointsStatement) (hSM : H.PadicMatrixUniformBound) (hTB : PadicSections.G.ArtinSchreierPicard.PicardTorsionBasisExists) (hTM : PadicSections.G.ArtinSchreierPicard.TM) (hEQ : PadicSections.G.JacobianPrimaryTorsionStatement.PrimaryTorsionContainsPrufer) : B2 :=
  PadicSections.G.JacobianHomomorphismConclusion.b2_main hZE hSM hTB hTM hEQ
end PadicSections.G.LocalCurveModels
