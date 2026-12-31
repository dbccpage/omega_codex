import Gln.ArtinConjecture.AllFields.Chains.CapCommutation
import Gln.ArtinConjecture.AllFields.Chains.Shuffle
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace MetaplecticCaps
open Ch Sys
variable {g : ℕ} {R W Y Z Γ I J : Type} [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup Z] [Fintype Z] [Group Γ]

structure IsClass (g : ℕ) (c : List Z → R) : Prop where
  inv : ∀ (l : List Z) z, l.length = g + 1 → c (l.map (· + z)) = c l
  closed : ∀ l : List Z, l.length = g + 2 → cob c l = 0

def mulBy (c : List Z → R) (σ : I → Y → Z) (t : List I) (f : Y → W) (y : Y) : W := c (t.map (σ · y)) • f y
def Mult (N : Submodule R (Y → W)) (φ : Y → Z) : Prop := ∀ u : Z → R, ∀ f ∈ N, (fun y => u (φ y) • f y) ∈ N

theorem mulBy_mem {N : Submodule R (Y → W)} {σ : I → Y → Z} (h : ∀ i, Mult N (σ i)) {f} (m : f ∈ N) (c : List Z → R) (t) : mulBy c σ t f ∈ N := by
  classical
  induction t generalizing c with
  | nil => exact N.smul_mem (c []) m
  | cons i t ih =>
    convert N.sum_mem (t := .univ) fun z _ => h i (if · = z then 1 else 0) _ (ih fun l => c (z :: l))
    ext; simp [mulBy]

theorem cob_mulBy (c : List Z → R) (σ : I → Y → Z) (f : Y → W) (t y) : cob (mulBy c σ · f) t y = cob c (t.map (σ · y)) • f y := by
  suffices ∀ c : Y → List Z → R, cob (fun t y => c y (t.map (σ · y)) • f y) t y = cob (c y) (t.map (σ · y)) • f y from this fun _ => c
  induction t with
  | nil => simp
  | cons i t ih => intro c; simp [cob, sub_smul, ih fun y l => c y (σ i y :: l)]

structure IsGauge (Φ : Sys R Γ J (Y → W)) (act : Γ → I → I) (σ : I → Y → Z) : Prop where
  eqv : ∀ γ y, ∃ (r : R) (y' : Y) (e : Z), (∀ f, Φ.ρ γ f y = r • f y') ∧ ∀ i, σ (act γ i) y = σ i y' + e
  sub : ∀ s i, Mult (Φ.sub s) (σ i)
  null : ∀ s i, Mult (Φ.null s) (σ i)

variable {Φ : Sys R Γ J (Y → W)} {c : List Z → R}

theorem IsGauge.pullCap {act : Γ → I → I} {σ} (h : IsGauge Φ act σ) (inv : ∀ (l : List Z) z, l.length = g + 1 → c (l.map (· + z)) = c l) (π : I → J)
    (e : ∀ γ i, π (act γ i) = Φ.act γ (π i)) : Sys.IsCap ⟨act, Φ.ρ, fun s => Φ.sub (s.map π), fun s => Φ.null (s.map π)⟩ Φ id π g (mulBy c σ) where
  act := e
  lin t _ := .of_comb fun r a _ b _ => by ext; simp [mulBy, smul_comm r]
  eqv γ t l a _ := funext fun y => by
    obtain ⟨r, y', e, a, b⟩ := h.eqv γ y
    simp [mulBy, a, ← inv (t.map (σ · y')) e (by simpa), Function.comp_def, b, smul_comm r]
  sub s t _ _ a m := mulBy_mem (h.sub _) m ..
  null s t _ _ a _ m := mulBy_mem (h.null _) m ..

theorem IsGauge.isCap {σ} (h : IsGauge Φ Φ.act σ) (inv : ∀ (l : List Z) z, l.length = g + 1 → c (l.map (· + z)) = c l) : Φ.IsCap Φ id id g (mulBy c σ) := by
  simpa only [List.map_id] using h.pullCap inv id fun _ _ => rfl

theorem IsGauge.pull {act : Γ → I → I} {σ} (h : IsGauge Φ act σ) (k : IsClass g c) (π : I → J) (e : ∀ γ i, π (act γ i) = Φ.act γ (π i)) :
    Sys.IsCocycle ⟨act, Φ.ρ, fun s => Φ.sub (s.map π), fun s => Φ.null (s.map π)⟩ Φ id π g (mulBy c σ) where
  toIsCap := h.pullCap k.inv π e
  closed s t _ l a _ := by
    convert Submodule.zero_mem _
    ext y; simp [cob_mulBy, k.closed, l]

theorem IsGauge.isCocycle {σ} (h : IsGauge Φ Φ.act σ) (k : IsClass g c) : Φ.IsCocycle Φ id id g (mulBy c σ) := by simpa only [List.map_id] using h.pull k id fun _ _ => rfl

theorem IsGauge.htpy {σ : J × Bool → _} (h : IsGauge Φ (fun γ i => (Φ.act γ i.1, i.2)) σ) (k : IsClass g c) (v : Φ.Valid) :
    (∀ b, Φ.IsCocycle Φ id id g (mulBy c fun i => σ (i, b))) ∧ Htpy R (-g) (Φ.cap Φ id g (mulBy c fun i => σ (i, false))) (Φ.cap Φ id g (mulBy c fun i => σ (i, true))) := by
  have e (b) : (mulBy (W := W) c fun i => σ (i, b)) = fun s => mulBy c σ (s.map (·, b)) := by ext; simp [mulBy, Function.comp_def]
  simp only [e]
  exact Swap.cap_dbl (Φ := Φ) (π := id) (h.pull k Prod.fst fun _ _ => rfl) v v

end MetaplecticCaps

end ArtinAllFields.EF.BlockStep₂
