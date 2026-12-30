import Gln.GaussianModel.ArthurParameters.AmbientVariety.HasseInvariants.Defs
import Gln.GaussianModel.Ramanujan.Lattice.Rational

namespace ArthurParameters.Ambient.Setup.Display

open RamanujanBound Hasse RamanujanBound.Witt Legs Matrix

variable {𝔖 : Setup} (x : 𝔖.Display 𝔖.k) {g g' : GL (Fin 𝔖.N) 𝔖.L}

local notation "Λ" => Lat.std (𝔖.F.W 𝔖.k) 𝔖.L 𝔖.N

theorem std_le_std {X : Mat 𝔖.N (𝔖.W₀ 𝔖.k)} (e : g'.1 = g.1 * X.map (𝔖.val (.id ..))) : g' • Λ ≤ g • Λ := by
  simp only [← Lat.ofSub_top (κ := 𝔖.k)]
  intro v m
  obtain ⟨y, -, rfl⟩ := Lat.mem_ofSub.1 m
  refine Lat.mem_ofSub.2 ⟨X.map (𝔖.point (.id ..)) *ᵥ y, trivial, ?_⟩
  change g.1 *ᵥ _ = g'.1 *ᵥ _
  rw [e, ← mulVec_mulVec]; exact congrArg _ (funext fun i => RingHom.map_mulVec ..)

theorem exists_stable (e : g.1 = x.g (.id ..)) (j : ℕ) : ∃ (h : GL (Fin 𝔖.N) 𝔖.L) (X : _), Lat.frob^[j] (g • Λ) = h • Λ ∧ Stable x X ∧
    h.1 * X.map (𝔖.val (.id ..)) = 𝔖.ϖL ^ 1 • x.g (.id ..) := by
  induction j with
  | zero => exact ⟨g, _, Function.iterate_zero_apply .., stable_ϖ x 1, by simp [Hasse.val_smul, e]⟩
  | succ j ih =>
    obtain ⟨h, X, a, s, b⟩ := ih
    refine ⟨.map 𝔖.σL h, dividedMulBack x X, ?_, s.next x.isBasic, s.val b⟩
    rw [Function.iterate_succ_apply', a, Lat.frob, Lat.map_smul_std]; rfl

theorem le_iterate (e : g.1 = x.g (.id ..)) (e' : g'.1 = g.1 * (wt (𝔖.ι₀ 𝔖.k) 𝔖.Tᶜ).map (𝔖.val (.id ..))) (j : ℕ) :
    g' • Λ ≤ Lat.frob^[j] (g • Λ) := by
  obtain ⟨h, X, a, s, b⟩ := x.exists_stable e j
  obtain ⟨Y, k⟩ := exists_mul_wt (T := 𝔖.T) (G := X) fun i j m => s 0 i j m
  rw [a]
  refine std_le_std (X := Y) ?_
  rw [← smul_right_inj 𝔖.ϖL_ne_zero, e', e, ← smul_mul_assoc, ← pow_one 𝔖.ϖL, ← b, mul_assoc, ← Matrix.map_mul, ← k, mul_assoc, wt_mul_compl,
    mul_smul_one, Hasse.val_smul, val_ϖ, mul_smul_comm, pow_one]

theorem exists_rational (e : g.1 = x.g (.id ..)) (e' : g'.1 = g.1 * (wt (𝔖.ι₀ 𝔖.k) 𝔖.Tᶜ).map (𝔖.val (.id ..))) :
    ∃ A : Lat 𝔖.F.O 𝔖.F.K 𝔖.N, g' • Λ ≤ A.extend 𝔖.k ∧ A.extend 𝔖.k ≤ g • Λ := by
  have h := x.le_iterate e e'
  generalize g • Λ = L, g' • Λ = M at h ⊢
  obtain ⟨A, ⟨a, b⟩, min⟩ := Lat.exists_minimal (P := fun A : 𝔖.F.WLat 𝔖.k 𝔖.N => A ≤ L ∧ ∀ j, M ≤ Lat.frob^[j] A) (l := M.level)
    ⟨le_rfl, h⟩ fun A h => Lat.level_mono (h.2 0)
  have inf (j : ℕ) (A B : 𝔖.F.WLat 𝔖.k 𝔖.N) : Lat.frob^[j] (A ⊓ B) = Lat.frob^[j] A ⊓ Lat.frob^[j] B :=
    Function.Semiconj₂.iterate (op := (· ⊓ ·)) (fun _ _ => Lat.map_inf _) j A B
  have l := left_eq_inf.1 (min (A ⊓ A.frob) ⟨inf_le_left.trans a, fun j => inf .. ▸ le_inf (b j) (b (j + 1))⟩ inf_le_left).symm
  obtain ⟨A, rfl⟩ := Lat.exists_extend (Lat.eq_of_level_le l (by simp)).ge
  exact ⟨A, b 0, a⟩

end ArthurParameters.Ambient.Setup.Display
