import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.Main

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat Orders Filter Topology

variable {G α : Type}

section
variable {V : Values} {X : Ops G V} {p : System G} {a c y : FreeRing G} {r : ℝ} {U : Submodule V.R X.M}

variable (X p a c r) in
def Ops.Codes : Prop := ∀ ⦃V'⦄ (Y : Ops G V'), (∀ y, X.act y = 0 → Y.act y = 0) → (Y.act (a + c)).ker = (Y.act c).ker ⊓ (Y.act a).ker ∧
  ∀ ⦃Z : Ops G V'⦄ ⦃f⦄, Y.IsHom Z .univ f → Z.space.dim ((Y.solved p).map f) = r * Z.space.dim (((Y.act c).ker.map f).map (Z.act a))

theorem Ops.IsHom.map_map {Y : Ops G V} {f} (h : X.IsHom Y .univ f) (U : Submodule V.R X.M) (y) : (U.map f).map (Y.act y) = (U.map (X.act y)).map f := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]; exact congrArg U.map (LinearMap.ext fun v => (h.act y v).symm)

open Classical in
theorem System.exists_codes (p : System G) (E : Option (p.ι ⊕ p.κ) → Option (p.ι ⊕ p.κ) → FreeRing G) : ∃ a c, ∀ ⦃V⦄ ⦃X : Ops G V⦄, Hall.IsUnits (X.act <| E · ·) →
    (∀ (k : Option p.κ) i u v, Commute (X.act (k.elim p.a p.b i)) (X.act (E u v))) → X.Codes p a c (Fintype.card (Option (p.ι ⊕ p.κ))) := by
  let ρ (k : Option p.κ) := ∑ i, E (k.map .inr) (some (.inl i)) * k.elim p.a p.b i
  refine ⟨ρ none, ∑ k, ρ (some k), fun _ X units comm V Y rel => ?_⟩
  have eq (a b) (e : X.act a = X.act b) : Y.act a = Y.act b := by simpa only [map_sub, sub_eq_zero, e, true_imp_iff] using rel (a - b)
  have transfer {Z : Ops G V} (eq : ∀ a b, X.act a = X.act b → Z.act a = Z.act b) : Hall.IsUnits (Z.act <| E · ·) :=
    { mul i j k l := by simpa [apply_ite] using eq (E i j * E k l) (if j = k then E i l else 0) (by simpa [apply_ite] using units.mul i j k l)
      sum := by simpa using eq (∑ i, E i i) 1 (by simpa using units.sum) }
  have mul (i j k l x) : Y.act (E i j) (Y.act (E k l) x) = if j = k then Y.act (E i l) x else 0 := congr($((transfer eq).mul i j k l) x).trans (by split_ifs <;> rfl)
  replace comm (k : Option p.κ) (i u v x) : Y.act (k.elim p.a p.b i) (Y.act (E u v) x) = Y.act (E u v) (Y.act (k.elim p.a p.b i) x) := by
    simpa using congr($(eq (k.elim p.a p.b i * E u v) (E u v * k.elim p.a p.b i) (by simpa using (comm ..).eq)) x)
  have pick (k l x) : Y.act (E (k.map .inr) (k.map .inr)) (Y.act (ρ l) x) = if k = l then Y.act (ρ k) x else 0 := by
    by_cases e : k = l <;> simp [ρ, mul, (Option.map_injective Sum.inr_injective).eq_iff, e]
  have rows (x) : Y.act (∑ k, ρ (some k)) x = 0 ↔ ∀ k, Y.act (ρ (some k)) x = 0 :=
    ⟨fun h k => by
      simpa only [map_sum, LinearMap.sum_apply, pick, Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_zero] using congr(Y.act (E ((some k).map .inr) ((some k).map .inr)) $h), by simp +contextual⟩
  have stable (u v) : (Y.solved p).map (Y.act (E u v)) ≤ Y.solved p := by
    rintro _ ⟨_, m, rfl⟩
    obtain ⟨x, z, rfl⟩ := Ops.mem_solved.1 m
    have this (k : Option p.κ) : ∑ i, Y.act (k.elim p.a p.b i) (Y.act (E u v) (x i)) = Y.act (E u v) (∑ i, Y.act (k.elim p.a p.b i) (x i)) := by simp [comm]
    exact Ops.mem_solved.2 ⟨_, fun k => (this k).trans ((congrArg _ (z k)).trans (map_zero _)), this none⟩
  have corner : (Y.solved p).map (Y.act (E none none)) = (Y.act (∑ k, ρ (some k))).ker.map (Y.act (ρ none)) := by
    refine le_antisymm ?_ ?_ <;> rintro _ ⟨v, m, rfl⟩
    · obtain ⟨x, z, rfl⟩ := Ops.mem_solved.1 m
      have this (k) : Y.act (ρ k) (∑ i, Y.act (E (some (.inl i)) none) (x i)) = Y.act (E (k.map .inr) none) (∑ i, Y.act (k.elim p.a p.b i) (x i)) := by simp [ρ, comm, mul]
      exact ⟨_, (rows _).2 fun k => (this k).trans ((congrArg _ (z k)).trans (map_zero _)), this none⟩
    have this (k : Option p.κ) : ∑ i, Y.act (k.elim p.a p.b i) (Y.act (E none (some (.inl i))) v) = Y.act (E none (k.map .inr)) (Y.act (ρ k) v) := by simp [ρ, comm, mul]
    exact ⟨_, Ops.mem_solved.2 ⟨_, fun k => (this k).trans ((congrArg _ ((rows v).1 m k)).trans (map_zero _)), (this none).trans (pick none none v)⟩, by simpa using pick none none v⟩
  refine ⟨le_antisymm (fun x (h : _ = 0) => ?_) fun x h => by rw [LinearMap.mem_ker, map_add, LinearMap.add_apply, h.1, h.2, add_zero], fun Z f hom => ?_⟩
  · have z : Y.act (ρ none) x = 0 := by simpa [pick, -Option.map_none] using congr(Y.act (E (.map .inr none) (.map .inr none)) $h)
    exact ⟨by rwa [map_add, LinearMap.add_apply, z, zero_add] at h, z⟩
  have d {U} := dim_unit (X := Y.tuple) (U := U) (transfer eq) (k := none)
  have meet : (Y.solved p ⊓ f.ker).map (Y.act (E none none)) = (Y.solved p).map (Y.act (E none none)) ⊓ f.ker := by
    refine le_antisymm (le_inf (Submodule.map_mono inf_le_left) ?_) fun x h => ⟨x, ⟨stable _ _ h.1, h.2⟩, let ⟨_, _, e⟩ := h.1; by simp [← e, mul]⟩
    rintro _ ⟨x, h, rfl⟩; exact (hom.act ..).trans (by rw [h.2, map_zero])
  rw [hom.map_map, ← corner, Mod.dim_map f, Mod.dim_map f, ← meet, mul_sub]
  exact congrArg₂ _ (d stable) (d fun _ _ _ ⟨x, h, e⟩ => e ▸ ⟨stable _ _ ⟨x, h.1, rfl⟩, (hom.act ..).trans (by rw [h.2, map_zero])⟩)

theorem Ops.dim_ker (X : Ops G V) (y) : X.space.dim (X.act y).ker = X.type (.image 1) - X.type (.image y) := by
  rw [type_one, type_image, ← Submodule.map_top, Mod.dim_map]; simp

theorem Ops.Codes.type (h : X.Codes p a c r) {V'} {Y : Ops G V'} (rel : ∀ y, X.act y = 0 → Y.act y = 0) : Y.type p = r * (Y.type (.image (a + c)) - Y.type (.image c)) := by
  have := (h Y rel).2 .one
  simp only [Module.End.one_eq_id, Submodule.map_id] at this
  rw [Mod.dim_map (Y.act a), ← (h Y rel).1, Y.dim_ker, Y.dim_ker] at this
  exact this.trans (by ring)

end

variable {𝒰 : Ultrafilter α} {V : α → Values} {X : ∀ i, Ops G (V i)} {U : ∀ i, Submodule (V i).R (X i).M} {ℓ : ℝ}

variable (X) in
def HasUnits : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ] [Nonempty μ] (s : Finset G), ∃ E : μ → μ → G, ∀ i,
  Hall.IsUnits ((X i).op <| E · ·) ∧ ∀ g ∈ s, ∀ u v, Commute ((X i).op (E u v)) ((X i).op g)

theorem HasUnits.codes (h : HasUnits X) (p : System G) : ∃ a c, ∃ r ≥ 0, ∀ i, (X i).Codes p a c r := by
  classical
  choose s _ m using fun z : Option p.κ × p.ι => exists_finset (mem_polys (z.1.elim p.a p.b z.2))
  obtain ⟨E, h⟩ := h (Option (p.ι ⊕ p.κ)) (Finset.univ.sup s)
  obtain ⟨a, c, k⟩ := p.exists_codes (.of <| E · ·)
  exact ⟨a, c, _, Nat.cast_nonneg _, fun i => k (by simpa using (h i).1) fun k j u v => .symm <| commute_polys _ (m (k, j)) fun g m => by
    simpa using (h i).2 g (Finset.mem_sup.2 ⟨_, Finset.mem_univ _, m⟩) u v⟩

local notation "frac" => portion 𝒰 (X := (Ops.space <| X ·))

theorem HasUnits.pieces (units : HasUnits X) (len : Tendsto (X · |>.space.len) 𝒰 (𝓝 ℓ)) (pos : 0 < ℓ) (h : ∀ i, (X i).Stable (U i))
    (free : ∀ y b, frac (fun i => U i ⊓ side (X i).tuple.X b y) = frac U * frac fun i => side (X i).tuple.X b y) (p : System G) :
    Alike 𝒰 (h · |>.sub.type p) (fun i => frac U * (X i).type p) ∧ Alike 𝒰 (h · |>.quot.type p) (fun i => (1 - frac U) * (X i).type p) ∧
      frac (fun i => (X i).solved p ⊓ U i) = frac U * frac (X · |>.solved p) := by
  obtain ⟨a, c, r, r0, codes⟩ := units.codes p
  have t := tendsto_dim len pos
  have im (y) := (t fun i => U i ⊓ ((X i).act y).range).sub ((t fun i => ((X i).act y).range).const_mul (frac U))
  have ker (y) := (t fun i => U i ⊓ ((X i).act y).ker).sub ((t fun i => ((X i).act y).ker).const_mul (frac U))
  have e₁ (y) : frac (fun i => U i ⊓ ((X i).act y).range) = frac U * frac fun i => ((X i).act y).range := free y true
  have e₂ (y) : frac (fun i => U i ⊓ ((X i).act y).ker) = frac U * frac fun i => ((X i).act y).ker := free y false
  have size := (t U).sub (len.const_mul (frac U))
  simp only [e₁, e₂, mul_assoc, sub_self, Ops.dim_ker, ← Ops.type_image, Ops.type_one] at im ker size
  have sub (y) : Alike 𝒰 (h · |>.sub.type (.image y)) fun i => frac U * (X i).type (.image y) := Tendsto.congr (fun i => by
    have := Mod.dim_map (A := (h i).sub.space) (B := (X i).space) (U i).subtype (.map ((h i).sub.act y) ⊤)
    rw [← (h i).subtype.map_map, Submodule.map_subtype_top, Mod.dim_map ((X i).act y), Submodule.ker_subtype, inf_bot_eq, Submodule.map_top, ← Ops.type_image, Mod.dim_bot] at this
    simp only [Pi.sub_apply]; linarith) (sub_self (0 : ℝ) ▸ size.sub (ker y))
  have image (i W) : (h i).quot.space.dim (.map (U i).mkQ W) = (X i).space.dim W - (X i).space.dim (U i ⊓ W) := by
    rw [Mod.dim_map (A := (X i).space) (B := (h i).quot.space), Submodule.ker_mkQ, inf_comm]
  have quot (y) : Alike 𝒰 (h · |>.quot.type (.image y)) fun i => (1 - frac U) * (X i).type (.image y) := Tendsto.congr (fun i => by
    have := image i (.map ((X i).act y) ⊤)
    rw [← (h i).mkQ.map_map, Submodule.map_top, Submodule.range_mkQ, Submodule.map_top, Submodule.map_top, ← Ops.type_image, ← Ops.type_image] at this
    simp only [Pi.sub_apply]; linarith) (neg_zero (G := ℝ) ▸ (im y).neg)
  have all {Y : ∀ i, Ops G (V i)} {s : ℝ} (k : ∀ y, Alike 𝒰 (Y · |>.type (.image y)) fun i => s * (X i).type (.image y)) (rel : ∀ i y, (X i).act y = 0 → (Y i).act y = 0) :
      Alike 𝒰 (Y · |>.type p) fun i => s * (X i).type p := by
    have := ((k (a + c)).sub (k c)).const_mul r
    rw [sub_self, mul_zero] at this
    exact this.congr fun i => by simp only [Pi.sub_apply, (codes i).type (rel i), (codes i).type fun _ => id]; ring
  have rel (i y) (z : (X i).act y = 0) : (h i).quot.act y = 0 := LinearMap.ext <| (U i).mkQ_surjective.forall.2 fun x => ((h i).mkQ.act y x).symm.trans (by rw [z]; rfl)
  refine ⟨all sub fun i y z => LinearMap.ext fun x => Subtype.ext (((h i).subtype.act y x).trans (by rw [z]; rfl)), all quot rel, ?_⟩
  have gap := (all quot rel).add ((t fun i => (X i).solved p ⊓ U i).sub ((t (X · |>.solved p)).const_mul (frac U)))
  have key (i) : (h i).quot.type p - (h i).quot.space.dim (((X i).solved p).map (U i).mkQ) ∈
      Set.Icc 0 (r * ((h i).quot.space.dim ((h i).quot.act c).ker - (h i).quot.space.dim (((X i).act c).ker.map (U i).mkQ))) := by
    refine ⟨sub_nonneg.2 (Mod.dim_mono _ ((h i).mkQ.solved_le p)), ?_⟩
    have := (codes i _ (rel i)).2 .one
    simp only [Module.End.one_eq_id, Submodule.map_id] at this
    rw [Ops.type, this, (codes i _ fun _ => id).2 (h i).mkQ, ← mul_sub, Mod.dim_map ((h i).quot.act a), Mod.dim_map ((h i).quot.act a)]
    have le : ((X i).act c).ker.map (U i).mkQ ≤ ((h i).quot.act c).ker := by rintro _ ⟨x, z, rfl⟩; exact ((h i).mkQ.act c x).symm.trans (by rw [z]; rfl)
    exact mul_le_mul_of_nonneg_left (by linarith [(h i).quot.space.dim_mono (inf_le_inf_right ((h i).quot.act a).ker le)]) r0
  conv at key => intro i; rw [image, image, (h i).quot.dim_ker, (X i).dim_ker, (X i).type_one, inf_comm (U i) ((X i).solved p)]
  have up := le_of_tendsto_of_tendsto' gap ((((quot 1).sub (quot c)).add (ker c)).const_mul r) fun i => by
    simp only [Pi.sub_apply, (X i).type_one, show (X i).type p = (X i).space.dim ((X i).solved p) from rfl]; linarith [(key i).2]
  have down := ge_of_tendsto' (b := 0) gap fun i => by simp only [Pi.sub_apply]; linarith! [(key i).1]
  exact mul_right_cancel₀ pos.ne' (by linarith)

end FormsAsCovers.Summit.Far.Words
