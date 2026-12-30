import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerClasses.Structure

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

def RescalingKeepsIndependence : Prop :=
  ∀ (q : ℕ), 2 ≤ q → ∀ (f : ℕ), 1 ≤ f → ∀ (t : ℕ) (s : Fin t → Fin 3 → (n : ℕ) → ZMod (q ^ n - 1)),
    (∀ i w m n, 1 ≤ n → m ∣ n → ZMod.cast (s i w n) = s i w m) → ExponentsIndependent q s →
    ExponentsIndependent (q ^ f) (fun i w n => (ZMod.cast (s i w (f * n)) : ZMod ((q ^ f) ^ n - 1)))

def RescalingKeepsFar : Prop :=
  ∀ (q : ℕ), 2 ≤ q → ∀ (f : ℕ), 1 ≤ f → ∀ (J : ℕ) (la : Fin J → (n : ℕ) → ZMod n),
    (∀ j m n, 1 ≤ n → m ∣ n → ZMod.cast (la j n) = la j m) → ExponentsPairwiseFar la →
    ∃ (la' : Fin J → (n : ℕ) → ZMod n) (i : Fin J → ℕ),
      (∀ j m n, 1 ≤ n → m ∣ n → ZMod.cast (la' j n) = la' j m) ∧ ExponentsPairwiseFar la' ∧ (∀ j, i j < f) ∧
      ∀ j n, 1 ≤ n →
        ((q : ZMod ((q ^ f) ^ n - 1)) ^ (la j (f * n)).val =
          ((q ^ f : ℕ) : ZMod ((q ^ f) ^ n - 1)) ^ (la' j n).val * (q : ZMod ((q ^ f) ^ n - 1)) ^ i j)

end KummerReductionSourceData
end G
end PadicSections
