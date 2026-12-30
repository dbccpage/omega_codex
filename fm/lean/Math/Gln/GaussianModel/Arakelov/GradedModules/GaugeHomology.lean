import Gln.GaussianModel.Varieties.Jets.RelativeLength
import Gln.GaussianModel.QuaternionForms.Length.Gauge

noncomputable section
namespace QuaternionForms.Gauge
open Submodule Function RamanujanBound GaussianVarieties.Jets
open scoped ENNReal
variable {Λ L M N : Type} [Ring Λ] [AddCommGroup L] [Module Λ L] [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N]

open Classical in
variable (Λ) in
def strict : Gauge Λ where
  of X Y := if X ≤ Y then 0 else ⊤
  map_left _ _ _ := by simp only [map_le_iff_le_comap]
  sup_left X X' Y := by by_cases h : X ≤ Y <;> simp [h]
  eq_zero h := by simp [h]
  le_of_fg {_ _ _ X Y r} h := by
    split_ifs with k
    · simp
    obtain ⟨m, a, b⟩ := SetLike.not_le_iff_exists.1 k
    simpa [b] using h (Λ ∙ m) (by simpa) (fg_span_singleton m)

@[simp] theorem strict_eq_zero {X Y : Submodule Λ M} : strict Λ X Y = 0 ↔ X ≤ Y := by simp [strict]

variable (Λ) in
def ofBig [BigLength Λ] : Gauge Λ where
  of := gap
  map_left f _ Y := (gap_comap f Y).symm
  sup_left X X' Y := by
    have e : gap (X ⊔ X') (X ⊔ Y) = gap X' (X ⊔ Y) :=
      le_antisymm (gap_mono (sup_le (le_sup_of_le_right le_sup_left) le_sup_left) le_rfl) (gap_le le_sup_right le_rfl)
    rw [gap, ← gap_add (B := X.map Y.mkQ), inf_eq_right.2 (map_mono le_sup_left), ← gap_comap, comap_map_mkQ, sup_comm Y, e, add_comm]; rfl
  eq_zero := gap_eq_zero
  le_of_fg {_ _ _ X Y r} h := moduleLength_le_of_fg fun B l ⟨s, e⟩ => by
    classical
    obtain ⟨t, a, rfl⟩ := Finset.subset_set_image_iff.1 (span_le.1 (e.trans_le l))
    have := h _ (span_le.2 a) ⟨t, rfl⟩
    rwa [gap, map_span, ← Finset.coe_image, e] at this

theorem ofBig_apply [BigLength Λ] (X Y : Submodule Λ M) : ofBig Λ X Y = gap X Y := rfl

@[simp] theorem ofBig_bot [BigLength Λ] (X : Submodule Λ M) : ofBig Λ X ⊥ = moduleLength Λ X := moduleLength_map₂ _ (LinearMap.ker_eq_bot.1 (ker_mkQ _))

variable (μ : Gauge Λ)

theorem le_of_rel (p : L →ₗ[Λ] M) (q : L →ₗ[Λ] N) (Z : Submodule Λ L) {X Y X' Y'} (onto : ∀ m ∈ X, ∃ z ∈ Z, p z = m ∧ q z ∈ X')
    (inj : ∀ z ∈ Z, p z ∈ X → q z ∈ Y' → p z ∈ Y) : μ X Y ≤ μ X' Y' :=
  let V := Z ⊓ X.comap p ⊓ X'.comap q
  calc μ X Y ≤ μ (V.map p) Y := μ.mono_left fun m h => have ⟨z, a, e, b⟩ := onto m h; ⟨z, ⟨⟨a, show p z ∈ X from e ▸ h⟩, b⟩, e⟩
    _ ≤ μ V (V ⊓ Y'.comap q) := by rw [μ.map_left]; exact μ.anti_right fun z h => inj z h.1.1.1 h.1.1.2 h.2
    _ ≤ μ X' Y' := by rw [μ.self_inf, ← μ.map_left]; exact μ.mono_left (map_le_iff_le_comap.2 inf_le_right)

theorem le_of_map (q : M →ₗ[Λ] N) {X Y X' Y'} (mem : ∀ m ∈ X, q m ∈ X') (inj : ∀ m ∈ X, q m ∈ Y' → m ∈ Y) : μ X Y ≤ μ X' Y' :=
  μ.le_of_rel .id q ⊤ (fun m h => ⟨m, trivial, rfl, mem m h⟩) fun z _ => inj z

theorem le_of_onto (p : N →ₗ[Λ] M) {X Y X' Y'} (onto : ∀ m ∈ X, ∃ z ∈ X', p z = m) (mem : ∀ z ∈ Y', p z ∈ Y) : μ X Y ≤ μ X' Y' :=
  μ.le_of_rel p .id ⊤ (fun m h => have ⟨z, a, e⟩ := onto m h; ⟨z, trivial, e, a⟩) fun z _ _ => mem z

theorem le_inf_add (X Y Z : Submodule Λ M) : μ X Z ≤ μ X Y + μ (X ⊓ Y) Z := by simpa using μ.triangle X (X ⊓ Y) Z

def homology (d : Module.End Λ M) (P Q : Submodule Λ M) : ℝ≥0∞ := μ (P ⊓ d.ker) (Q.map d)

@[simp] theorem homology_top (d : Module.End Λ M) : μ.homology d ⊤ ⊤ = μ d.ker d.range := by simp [homology]

variable {d : Module.End Λ M} {d' : Module.End Λ N} {f : M →ₗ[Λ] N} {P Q : Submodule Λ M}

theorem homology_map (h : ∀ m, f (d m) = d' (f m)) (i : Injective f) : μ.homology d' (P.map f) (Q.map f) = μ.homology d P Q := by
  have e : d' ∘ₗ f = f ∘ₗ d := LinearMap.ext fun m => (h m).symm
  rw [homology, map_inf_eq_map_inf_comap, ← LinearMap.ker_comp, ← map_comp, e, map_comp, μ.map_eq i,
    LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 i), homology]

theorem hexagon (dd : ∀ m, d (d m) = 0) (h : ∀ m, f (d m) = d' (f m)) (p : ∀ m ∈ P, d m ∈ Q) (q : ∀ m ∈ Q, d m ∈ P) : ∃ u v,
    μ.homology d P Q = μ (P ⊓ f.ker ⊓ d.ker) (Q.map d) + u ∧ μ.homology d' (P.map f) (Q.map f) = u + v ∧
    μ.homology d (Q ⊓ f.ker) (P ⊓ f.ker) = v + μ (Q ⊓ f.ker ⊓ d.ker) (P.map d) := by
  have e : d' ∘ₗ f = f ∘ₗ d := LinearMap.ext fun m => (h m).symm
  have b : Q.map d ≤ P ⊓ d.ker := map_le_iff_le_comap.2 fun m k => ⟨q m k, dd m⟩
  let Z := P ⊓ f.ker.comap d
  have z : P ⊓ d.ker ≤ Z := inf_le_inf_left _ (comap_mono bot_le)
  refine ⟨μ (P ⊓ d.ker) (Q.map d ⊔ f.ker), μ Z (P ⊓ f.ker ⊔ d.ker), ?_, ?_, ?_⟩
  · rw [homology, inf_right_comm, sup_comm, ← μ.self_inf _ (_ ⊔ _), ← inf_sup_assoc_of_le _ b, ← μ.sup_left, sup_eq_right.2 inf_le_left]
  · rw [homology, map_inf_eq_map_inf_comap, ← LinearMap.ker_comp, ← map_comp, e, map_comp, μ.map_map, LinearMap.ker_comp]
    change μ Z _ = _
    rw [← sup_eq_right.2 z, μ.sup_left, sup_eq_right.2 z, ← sup_assoc, sup_eq_left.2 b, ← μ.self_inf Z, ← μ.self_inf Z (_ ⊓ f.ker ⊔ _)]
    congr 2
    simp only [Z, inf_comm P (comap _ _), inf_assoc]
    congr 1
    rw [sup_comm _ f.ker, sup_comm _ d.ker, ← inf_sup_assoc_of_le _ inf_le_left, ← inf_sup_assoc_of_le _ inf_le_left, sup_comm]
  · have k : Z.map d = Q ⊓ f.ker ⊓ d.ker ⊓ P.map d :=
      le_antisymm (map_le_iff_le_comap.2 fun m k => ⟨⟨⟨p m k.1, k.2⟩, dd m⟩, m, k.1, rfl⟩) (by rintro _ ⟨k, m, l, rfl⟩; exact ⟨m, ⟨l, k.1.2⟩, rfl⟩)
    rw [← μ.map_map, k, add_comm, ← μ.inf_right, inf_eq_right.2 (map_mono inf_le_left), homology]

theorem herbrand (dd : ∀ m, d (d m) = 0) (h : ∀ m, f (d m) = d' (f m)) (p : ∀ m ∈ P, d m ∈ Q) (q : ∀ m ∈ Q, d m ∈ P) :
    μ.homology d P Q + μ.homology d (Q ⊓ f.ker) (P ⊓ f.ker) + μ.homology d' (Q.map f) (P.map f) =
    μ.homology d Q P + μ.homology d (P ⊓ f.ker) (Q ⊓ f.ker) + μ.homology d' (P.map f) (Q.map f) := by
  obtain ⟨_, _, a, b, c⟩ := μ.hexagon dd h p q
  obtain ⟨_, _, a', b', c'⟩ := μ.hexagon dd h q p
  rw [a, b, c, a', b', c']; ring

theorem homology_le {d₀ : Module.End Λ L} {g : L →ₗ[Λ] M} (dd : ∀ m, d (d m) = 0) (h : ∀ m, f (d m) = d' (f m)) (k : ∀ m, g (d₀ m) = d (g m))
    (i : Injective g) (e : Exact g f) (s : Surjective f) : μ d₀.ker d₀.range ≤ μ d.ker d.range + μ d'.ker d'.range ∧
    μ d.ker d.range ≤ μ d₀.ker d₀.range + μ d'.ker d'.range ∧ μ d'.ker d'.range ≤ μ d₀.ker d₀.range + μ d.ker d.range := by
  obtain ⟨u, v, a, b, c⟩ := μ.hexagon (P := ⊤) (Q := ⊤) dd h (by simp) (by simp)
  have l := μ.homology_map (P := ⊤) (Q := ⊤) k i
  simp only [top_inf_eq, Submodule.map_top, LinearMap.range_eq_top.2 s, homology_top, ← e.linearMap_ker_eq] at a b c l
  rw [← l, a, b, c]
  exact ⟨(add_comm ..).trans_le (add_le_add le_self_add le_add_self), add_le_add le_add_self le_self_add,
    (add_comm ..).trans_le (add_le_add le_self_add le_add_self)⟩

end QuaternionForms.Gauge
