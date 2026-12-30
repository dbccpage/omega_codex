import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.LatticeWordLimit

noncomputable section

namespace FormsAsCovers.Summit.Far.Words.Case

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Set Orders Filter Topology

variable {α : Type*} {K Φ Arr B J I E : Type} [OpField K] [OpField Φ] [Consts K Φ] [Serves K Φ] {Q : Set Site} {c : NNReal} (count : Q.Countable) (b : Blocks Q)
  (part : Fin 3 → Option B) {𝓘 : Ultrafilter α} {X X' : α → Case K Φ Arr B J I E Q} {𝒰 𝒱 : Ultrafilter (Tuple (Words.Sym (Name K Φ Arr J I E) Φ))}

def density (X : Case K Φ Arr B J I E Q) (n : ℕ) (y : FreeRing (Gen K J ℕ (Fin 3 × I))) : ℝ :=
  X.R.gauge (layout part).levels (.range n) (FreeRing.map (.op <| .own ·) y) ((X.cube count b part).word (.range n)) / X.len

theorem rank_comap {G H : Type} (𝒰 : Ultrafilter (Tuple G)) (j : H → G) (a) : rank (𝒰.map (.comap j)) a = rank 𝒰 (FreeRing.map j a) :=
  tendsto_nhds_unique ((tendsto_share (𝒰.map (.comap j)) _).comp tendsto_map) (tendsto_share 𝒰 (·.X.im (FreeRing.map j a)))

variable {count b part}

theorem IsLimit.compares (h : IsLimit c count b part (map X 𝓘) 𝒰) (k : IsLimit c count b part (map X' 𝓘) 𝒱) (pos : 0 < (c : ℝ)) {o : I} {D : ℝ} (D0 : 0 < D)
    (idem : ∀ᶠ i in 𝓘, ∀ Y ∈ ({X i, X' i} : Set _), ∀ p, letI e : FreeRing (Slot J I E) := .of (.inr (p, .inl o)); (Y.lift part).type (.image (e * e - e)) = 0)
    (among : ∀ n, ∀ x ∈ polys (gens .univ False {z | z.2.1 ≠ 2}), ∀ a ∈ polys (gens .univ False {z | z.2.1 ≠ 2}), ∀ ε > 0, ∀ᶠ i in 𝓘,
      (X i).density count b part n (x * a) - (X i).density count b part n x ≤ D * ((X' i).density count b part n (x * a) - (X' i).density count b part n x) + ε)
    (null : ∀ l : Site, Dominates (meanRank (𝒱.map (.comap (.op <| .own ·)))) o (gens {a | Lies {l}ᶜ a} False ({l}ᶜ ×ˢ {z | z.1 ∈ ({0, 1} : Set _)})) l (1, ·) (0, ·)) :
    Compares (𝒰.map (.comap (.op <| .own ·))) (𝒱.map (.comap (.op <| .own ·))) o := by
  have zero {X : α → Case K Φ Arr B J I E Q} {𝒰} (h : IsLimit c count b part (map X 𝓘) 𝒰) (l p) 
      (e : ∀ᶠ i in 𝓘, letI e : FreeRing (Slot J I E) := .of (.inr (p, .inl o)); ((X i).lift part).type (.image (e * e - e)) = 0) :
      letI e : FreeRing (Gen K J ℕ (Fin 3 × I)) := .of (.inr (.inr (l, p, o))); Orders.rank (𝒰.map (.comap (.op <| .own ·))) (e * e - e) = 0 := by
    let x : FreeRing (Slot J I E) := .of (.inr (p, .inl o))
    have : Orders.rank (𝒰.map (.comap (.op <| Slot.name l ·))) (x * x - x) = 0 := tendsto_nhds_unique ((h.term l (made_side (mem_polys (x * x - x)) true)).comp tendsto_map) <|
      tendsto_const_nhds.congr' <| e.mono fun i e => .symm <| div_eq_zero_iff.2 <| .inl ((Ops.type_image ..).symm.trans e)
    simpa [rank_comap, x, Slot.name] using this
  refine ⟨h.ordered, k.ordered, fun l p => ⟨zero h l p (idem.mono fun _ h => h _ (.inl rfl) p), zero k l p (idem.mono fun _ h => h _ (.inr rfl) p)⟩,
    ⟨D, D0, fun x a m m' => le_of_forall_pos_le_add fun ε p => ?_⟩, null⟩
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p (3 + 2 * D)
  let j := FreeRing.map fun g => (Sym.op (.own g) : Words.Sym (Name K Φ Arr J I E) Φ)
  obtain ⟨n, ⟨p₁, p₂⟩, p₃, p₄⟩ := (((h.rank (j x) δ q).and (h.rank (j (x * a)) δ q)).and ((k.rank (j x) δ q).and (k.rank (j (x * a)) δ q))).exists
  obtain ⟨i, ⟨p₁, p₂⟩, ⟨p₃, p₄⟩, le⟩ := ((eventually_map.1 (p₁.and p₂)).and ((eventually_map.1 (p₃.and p₄)).and (among n x m a m' _ (mul_pos q (pow_pos pos n))))).exists
  replace le := div_le_div_of_nonneg_right le (pow_pos pos n).le
  simp only [density, Rule.gauge, add_div, mul_div_assoc, sub_div, div_div, mul_comm _ ((c : ℝ) ^ n), mul_div_cancel₀ _ (pow_pos pos n).ne'] at le
  simp only [rank_comap]
  linarith [(abs_le.1 p₁).1, (abs_le.1 p₂).2, mul_le_mul_of_nonneg_left (abs_le.1 p₃).2 D0.le, mul_le_mul_of_nonneg_left (abs_le.1 p₄).1 D0.le]

def onPart (p : Fin 3) : J ⊕ I ⊕ E → Slot J I E := Sum.map id (p, ·)

variable (part) in
def excess (X : Case K Φ Arr B J I E Q) (o : I) (U : Formula (J ⊕ I ⊕ E)) (p : Fin 3) : ℝ := letI Y := (X.lift part).comap (onPart p)
  Y.space.dim ((Y.act (.of (.inr (.inl o)))).range ⊔ U Y.tuple) - Y.space.dim (U Y.tuple)

theorem comap_comap {G H L : Type} (Z : Tuple G) (j : H → G) (k : L → H) : (Z.comap j).comap k = Z.comap (j ∘ k) :=
  congrArg (fun a => (⟨Z.V, Z.X.M, Z.X.finite, a⟩ : Tuple L)) (FreeRing.hom_ext (by simp))

theorem made_comap {G H : Type} (j : H → G) {T U} (h : Made T U) : Made (j '' T) fun Z : Tuple G => U (Z.comap j) := by
  induction h with
  | bot => exact .bot
  | top => exact .top
  | sup _ _ p q => exact p.sup q
  | inf _ _ p q => exact p.inf q
  | map _ m p => exact p.map (map_mem m (mapsTo_image j T))
  | comap _ m p => exact p.comap (map_mem m (mapsTo_image j T))

abbrev views (𝒰 : Ultrafilter (Tuple (Words.Sym (Name K Φ Arr J I E) Φ))) := view 𝒰 (.op <| .own ·) fun l p e => .op (.shared l p e)

variable (K) in
def inView : J ⊕ I ⊕ E → (I ⊕ K ⊕ J) ⊕ E := Sum.elim (.inl <| .inr <| .inr ·) (Sum.map .inl id)

theorem IsLimit.view (h : IsLimit c count b part (map X 𝓘) 𝒰) (p l) {T U} (m : Made T U) :
    Tendsto (fun i => ((X i).lift part).space.dim (U (((X i).lift part).comap (onPart p)).tuple) / (c * (X i).len)) 𝓘 (𝓝 (share (views 𝒰 p l) (U <| ·.comap (inView K)))) := by
  convert (h.term l (made_comap (onPart p) m)).comp tendsto_map using 2 with i
  · exact congrArg (fun Z : Tuple _ => Z.X.dim (U Z) / (c * (X i).len)) (((X i).lift part).tuple_comap (onPart p)).symm
  refine tendsto_nhds_unique ((tendsto_share (views 𝒰 p l) _).comp tendsto_map) (((tendsto_share (𝒰.map _) _).comp tendsto_map).congr fun Z => ?_)
  refine congrArg (fun Z : Tuple _ => Z.X.dim (U Z) / Z.X.len) ((comap_comap Z _ (onPart p)).trans (.trans (congrArg Z.comap ?_) (comap_comap Z _ (inView K)).symm))
  ext (_ | _ | _) <;> rfl

theorem eventually_excess_lt [RamanujanBound.IsHard (lin K)] {T U} (m : Made T U) {ε : ℝ} (p : 0 < ε) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ⦃α : Type*⦄ ⦃Φ Arr B : Type⦄ [OpField Φ] [Consts K Φ] [Serves K Φ]
    ⦃Q count b part c 𝒰 𝒱 o⦄ ⦃𝓘 : Ultrafilter α⦄ ⦃X : α → Case K Φ Arr B J I E Q⦄, IsLimit c count b part (map X 𝓘) 𝒰 → Compares (𝒰.map (.comap (.op <| .own ·))) 𝒱 o →
      (∀ s, .inr (.inr s) ∈ T → DefinesAt (views 𝒰 1) (views 𝒰 0) (.range .inl) (.of (.inr s)) δ) →
        ∀ᶠ i in 𝓘, ((X i).excess part o U 0 - (X i).excess part o U 1) / (c * (X i).len) < ε := by
  filter_upwards [eventually_excess_le (made_comap (inView K) m) (half_pos p)] with δ all α Φ Arr B _ _ _ Q count b part c 𝒰 𝒱 o 𝓘 X h k defined
  obtain ⟨l, le⟩ := all k fun s i => defined s (by simpa [inView] using i)
  have lim (p) := (h.view p l ((made_side (mem_polys (.of (.inr (.inl o)))) true).sup (made_univ m))).sub (h.view p l m)
  simp only [← sub_div] at lim
  have eq (p) : Orders.excess (views 𝒰 p l) (·.X.im (.of (.inl (.inl o)))) (U <| ·.comap (inView K)) = share (views 𝒰 p l)
      (fun Z => ((side ·.X true (.of (.inr (.inl o)))) ⊔ U : Formula _) (Z.comap (inView K))) - share (views 𝒰 p l) (U <| ·.comap (inView K)) :=
    congrArg (share _ · - _) (funext fun Z => congrArg (Z.X.im · ⊔ U (Z.comap (inView K))) (FreeRing.map_of (inView K) (.inr (.inl o))).symm)
  have small := (sub_le_iff_le_add'.2 le).trans_lt (half_lt_self p)
  rw [eq, eq] at small
  simpa only [← sub_div] using! ((lim 0).sub (lim 1)).eventually_lt_const small

end FormsAsCovers.Summit.Far.Words.Case
