import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.PartialFrobenius

namespace ArthurParameters.Spectator.Round.Plane

open Function Line

variable {k K : Type} [Field k] [CommRing K] [Algebra k K] {c Q b : ℕ} {P : Plane k K c} {F σ : K →+* K}

variable (P) in
structure Coords (F : K →+* K) (Q b : ℕ) (d : ℤ) (v : K) where
  l : Fin Q → K →+ K
  x : Fin Q → K
  mul (a z t) : l a (F z * t) = z * l a t
  l_mem (a) (j m : ℤ) : ∀ z ∈ P.S j (Q * m), l a z ∈ P.S j (m + b)
  x_mem (a) : x a ∈ P.S 0 d
  sum (z) : ∑ a, F (l a z) * x a = F (v ^ (b + 1)) * z

def Coords.pow (U : P.Coords F Q b (Q - 1) 1) (h : ∀ e, P.RaisesCoordinatesToPowers (F ^ e) 1 (Q ^ e)) (l : 2 ≤ Q) : ∀ e, P.Coords (F ^ e) (Q ^ e) (2 * b) ((Q ^ e : ℕ) - 1) 1
  | 0 => ⟨fun _ => .id K, fun _ => 1, fun _ _ _ => rfl, fun _ j m _ h => P.mono h le_rfl (by simp), fun _ => P.one le_rfl (by simp), fun z => (Fin.sum_univ_one _).trans (by simp)⟩
  | e + 1 =>
    let V := U.pow h l e
    { l a := (U.l (finProdFinEquiv.symm a).2).comp (V.l (finProdFinEquiv.symm a).1)
      x a := (F ^ e) (U.x (finProdFinEquiv.symm a).2) * V.x (finProdFinEquiv.symm a).1
      mul a z t := (congrArg _ (V.mul _ (F z) t)).trans (U.mul ..)
      l_mem a j m z H := P.mono (U.l_mem _ j (m + b) _ (P.mono (V.l_mem _ j (Q * m) z (by simpa [pow_succ, mul_assoc] using H)) le_rfl (by zify at l; push_cast; nlinarith)))
      x_mem a := P.mul' ((h e).mem (U.x_mem _)) (V.x_mem _) (by simp) (by push_cast [pow_succ]; linarith)
      sum z := (finProdFinEquiv.symm.sum_comp fun a => (F ^ e) (F (U.l a.2 (V.l a.1 z))) * ((F ^ e) (U.x a.2) * V.x a.1)).trans <| by
        simp only [Fintype.sum_prod_type, ← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum, U.sum, one_pow, map_one, one_mul, V.sum] }

variable (P) in
structure Symmetry (σ : K →+* K) : Prop where
  inv : Involutive σ
  y : σ P.y = P.y⁻¹.1
  mem {j m : ℤ} {x} : x ∈ P.S j m → (P.y ^ m).1 * σ x ∈ P.S j m

def Coords.flip (U : P.Coords F Q b Q 1) (h : P.RaisesCoordinatesToPowers F 1 Q) (s : P.Symmetry σ) (comm : ∀ x, F (σ x) = σ (F x)) : P.Coords F Q b Q P.y where
  l a := .mk' (fun z => P.y ^ b * σ (U.l a (σ z))) (by simp [mul_add])
  x a := P.y ^ Q * σ (U.x a)
  mul a z t := by simp [← comm, U.mul, s.inv _, mul_left_comm]
  l_mem a j m z H := by
    have y : σ (P.y ^ m).1 = (P.y ^ (-m)).1 := by rw [← inv_zpow', ← show Units.map σ.toMonoidHom P.y = P.y⁻¹ from Units.ext s.y, ← map_zpow]; rfl
    have := s.mem (U.l_mem a j m _ (s.mem H))
    rwa [← map_unit_zpow h.y, U.mul, map_mul, y, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel_comm, zpow_natCast] at this
  x_mem a := by simpa using s.mem (U.x_mem a)
  sum z := by
    simp only [AddMonoidHom.mk'_apply, map_mul F, mul_mul_mul_comm _ (F (σ _)), ← Finset.mul_sum]
    simp only [comm, ← map_mul, ← map_sum, U.sum]
    simp [s.inv _, pow_succ, h.y]

theorem Coords.frame (U : P.Coords F Q b (Q - 1) 1) (h : P.RaisesCoordinatesToPowers F 1 Q) (s : P.Symmetry σ) (comm : ∀ x, F (σ x) = σ (F x)) {ℜ : (base k 5).Alg}
    (R : Rees ℜ (fun j => P.S j j) P.coords) : ∃ U : Frame (lattice R h 0), U.twist = b ∧ U.c = b + 1 ∧ Fintype.card U.ι = 6 * Q := by
  replace U : P.Coords F Q b Q 1 := { U with x_mem a := P.mono (U.x_mem a) }
  have V := U.flip h s comm
  have o := P.one zero_le_one le_rfl
  have H (i) : ∃ t ∈ P.S 1 0, ∃ (v : _) (_ : P.Coords F Q b Q v), t * v = P.coords i := by
    fin_cases i
    exacts [⟨_, o, _, U, mul_one _⟩, ⟨_, o, _, V, one_mul _⟩, ⟨_, P.w_mem, _, U, mul_one _⟩, ⟨_, P.w_mem, _, V, rfl⟩, ⟨_, zero_mem _, _, U, mul_one _⟩, ⟨_, zero_mem _, _, U, mul_one _⟩]
  choose t mem v U e using H
  exact ⟨
    { ι := Fin (5 + 1) × Fin Q
      twist := b
      c := b + 1
      l a := (AddMonoidHom.mulLeft (t a.1 ^ b)).comp ((U a.1).l a.2)
      l_smul := by simp [Coords.mul, mul_left_comm]
      l_mem a e z m := P.mul' (P.pow (mem _) b) ((U a.1).l_mem _ e e z (Γ_le_S m))
      x i a := if a.1 = i then F (t i) * (U i).x a.2 else 0
      x_mem i a := ite_mem.2 ⟨fun _ => S_le_Γ (P.mul (h.mem (mem i)) ((U i).x_mem _)), fun _ => zero_mem _⟩
      sum i _ z _ := by
        rw [Fintype.sum_prod_type, Fintype.sum_eq_single i (by simp +contextual), ← e, mul_pow, map_mul, smul_eq_mul, mul_assoc, ← (U i).sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by simp; ring }, rfl, rfl, by simp⟩

end ArthurParameters.Spectator.Round.Plane
