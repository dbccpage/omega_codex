import Gln.GaussianModel.ArthurParameters.AmbientVariety.HasseInvariants.BoundedQuasiIsogeny
import Gln.GaussianModel.ArthurParameters.AmbientVariety.HasseInvariants.Truncation

namespace ArthurParameters.Ambient.Setup.Display

open Hasse RamanujanBound.Witt

theorem exists_lies (𝔖 : Setup) (n : ℕ) : ∃ Q, ∀ (S : Type) [CommRing S] [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S] (x : 𝔖.Display S),
    x.PoleLE n → (∀ j, x.t j = 0) → x.Lies Q := by
  obtain ⟨Q, h⟩ := Exact.exists_lies 𝔖 (n + 3)
  obtain ⟨j, k⟩ := 𝔖.exists_turn
  refine ⟨Q * 𝔖.F.p ^ j, fun S _ _ _ x p z => ?_⟩
  have s : 𝔖.Short x.window := fun j l => z ⟨j, l⟩
  obtain ⟨y, e⟩ := exists_exact (x := x.map (Root.into 𝔖 _ j)) (s.map _)
    (fun b u m v m' => congr($(turn_map (Root.into 𝔖 _ j) x.window b) u v).trans (k S _ s b u m v m')) fun _ => p _
  exact lies_of_map (Root.into 𝔖 _ j) (fun _ => id) (e ▸ h _ y)

theorem isBasic {𝔖 : Setup} (x : 𝔖.Display 𝔖.k) : x.window.IsBasic :=
  let ⟨_, k⟩ := 𝔖.exists_turn; fun b i m j m' => eq_zero_of_pow_eq_zero (k _ x.window (x.short (.id ..)) b i m j m')

end ArthurParameters.Ambient.Setup.Display
