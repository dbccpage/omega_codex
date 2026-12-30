import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.Rules

open Matrix
namespace MumfordTateTateForms.LG.LevelRing.Q
variable {A R κ : Type} [CommRing A] [CommRing R] {n g : ℕ}

def mkD (δ : A → A) (a : ∀ x y, δ (x + y) = δ x + δ y) (m : ∀ x y, δ (x * y) = x * δ y + y * δ x) : Derivation ℤ A A :=
  Derivation.mk' (AddMonoidHom.mk' δ a).toIntLinearMap m
theorem mkD_apply (δ : A → A) (a m x) : mkD δ a m x = δ x := rfl
theorem liftD {j : A →+* R} (hj : Function.Injective j) (δ : Derivation ℤ R R) (h : ∀ x ∈ j.range, δ x ∈ j.range) :
    ∃ δ' : Derivation ℤ A A, ∀ a, j (δ' a) = δ (j a) := by
  choose f hf using fun a => h (j a) ⟨a, rfl⟩
  exact ⟨mkD f (fun x y => hj (by simp [hf])) fun x y => hj (by simp [hf]), hf⟩

structure Emb (j : A →+* R) (X : Dat A n g κ) (Y : Dat R n g κ) : Prop where
  inj : Function.Injective j
  L : X.L.map j = Y.L
  u : ∀ a b, j (X.u a b) = Y.u a b
  ph : ∀ a b, j (X.ph a b) = Y.ph a b
  d : ∀ s x, j (X.d s x) = Y.d s (j x)
  D : ∀ s x, j (X.D s x) = Y.D s (j x)
  c : ∀ ν s t, j (X.c ν s t) = Y.c ν s t
  y : ∀ ν, j (X.y ν) = Y.y ν

theorem map_chart_closure_eq {β : Type} (j : A →+* R) (L : Subring A) (u : κ → β → A) (s : Set κ) :
    (Subring.closure (L ∪ {x | ∃ i ∈ s, ∃ k, x = u i k})).map j = Subring.closure (L.map j ∪ {x | ∃ i ∈ s, ∃ k, x = j (u i k)}) := by
  rw [RingHom.map_closure, Set.image_union]
  congr 2
  ext x
  constructor
  · rintro ⟨_, ⟨i, hi, k, rfl⟩, rfl⟩; exact ⟨i, hi, k, rfl⟩
  · rintro ⟨i, hi, k, rfl⟩; exact ⟨_, ⟨i, hi, k, rfl⟩, rfl⟩
theorem mem_of {j : A →+* R} (hj : Function.Injective j) {S : Subring A} {T : Subring R} (e : S.map j = T) (x) : x ∈ S ↔ j x ∈ T := by
  rw [← e]
  exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, h, e⟩ => hj e ▸ h⟩

variable {j : A →+* R} {X : Dat A n g κ} {Y : Dat R n g κ}
theorem Emb.B (h : Emb j X Y) (a : Gen1 X) (b : Gen1 Y) (s) : (X.B s).map j = Y.B s := by
  rw [(a s).1, (b s).1, chB, chB, map_chart_closure_eq, h.L]; simp only [h.u]
theorem Emb.G (h : Emb j X Y) (a : Gen1 X) (b : Gen1 Y) (s) : (X.G s).map j = Y.G s := by
  rw [(a s).2, (b s).2, chG, chG, map_chart_closure_eq, h.B a b]; simp only [h.ph]
theorem Emb.rules (h : Emb j X Y) (a : Gen1 X) (b : Gen1 Y) (r : Y.Rules) : X.Rules := by
  have L := mem_of h.inj h.L
  have B := fun s => mem_of h.inj (h.B a b s)
  have G := fun s => mem_of h.inj (h.G a b s)
  constructor <;> simp only [L, B, G, ← h.inj.eq_iff, map_mul, map_one, map_zero, map_sub, map_add, map_sum, map_neg, apply_ite j,
    h.u, h.ph, h.d, h.D, h.c, h.y]
  · exact r.coc
  · exact ⟨fun _ _ _ => r.com.1 .., fun _ _ _ => r.com.2.1 .., fun _ _ _ => r.com.2.2 ..⟩
  · exact ⟨fun s x => r.base.1 s _, fun ν => ⟨fun x => (r.base.2 ν).1 _, (r.base.2 ν).2⟩⟩
  · exact r.du
  · exact r.dph
  · exact r.hor

theorem exists_emb (hj : Function.Injective j) (b : Gen1 Y) (r : Y.Rules) (e : j.range = Y.G Set.univ) : ∃ X : Dat A n g κ, X.Gen ∧ Emb j X Y := by
  have B : ∀ {s x}, x ∈ Y.B s → x ∈ Y.G Set.univ := fun h => b.chartRing_le_largeRing_of_generated _ (b.monoB (Set.subset_univ _) h)
  have L : ∀ {x}, x ∈ Y.L → x ∈ Y.G Set.univ := fun h => B (b.base_le_chartRing_of_generated ∅ h)
  have hd : ∀ s, ∀ x ∈ j.range, Y.d s x ∈ j.range := fun s => by
    rw [e]
    refine b.dG _ (fun x hx => r.base.1 s x hx ▸ zero_mem _) (fun i _ k => ?_) fun i _ k => ?_ <;> induction s using Fin.addCases with
    | left s => first | exact B (r.du ..).2.2 | exact B (r.dph ..).2.2
    | right s => first | exact (r.du i k s).1 ▸ zero_mem _ | (rw [(r.dph i s k).1]; split_ifs <;> simp)
  have hD : ∀ s, ∀ x ∈ j.range, Y.D s x ∈ j.range := fun s => by
    rw [e]
    refine b.dG _ (fun x hx => L ((r.base.2 s).1 x hx)) (fun i _ k => ?_) fun i _ k => b.monoG (Set.subset_univ _) ((r.hor s i).1 k)
    refine (add_mem_cancel_right ?_).1 (B ((r.hor s i).2 k))
    exact sum_mem fun _ _ => sum_mem fun _ _ => mul_mem (mul_mem (L ((r.base.2 s).2.1 ..)) (b.ph (Set.mem_univ _) _)) (B (r.du ..).2.2)
  choose d hd using fun s => liftD hj _ (hd s)
  choose D hD using fun s => liftD hj _ (hD s)
  have P := fun i k => b.ph (Set.mem_univ i) k
  rw [← e] at B L P
  choose u hu using fun i k => B (b.u (Set.mem_univ i) k)
  choose ph hph using P
  choose c hc using fun ν s t => L ((r.base.2 ν).2.1 s t)
  choose y hy using fun ν => L (r.base.2 ν).2.2.1
  let X : Dat A n g κ := ⟨Y.L.comap j, chB (Y.L.comap j) u, fun s => chG (chB (Y.L.comap j) u s) ph s, u, ph, d, D, c, y⟩
  have E : Emb j X Y := ⟨hj, Subring.map_comap_eq_self fun _ => L, hu, hph, hd, hD, hc, hy⟩
  have a : Gen1 X := fun _ => ⟨rfl, rfl⟩
  exact ⟨X, ⟨a, eq_top_iff.2 fun x _ => (mem_of hj (E.G a b _) x).2 (e ▸ ⟨x, rfl⟩)⟩, E⟩

end MumfordTateTateForms.LG.LevelRing.Q
