import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.HullVolumes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Lattice.Spans

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Second
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal Pairing
open Subquotient₃ (ScaledKernel)
open Boxes (isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr Faithful Surface)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {K F P Q J : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F Q} [Divisors P] {d : ℕ} {X : Summit.Model P d} {g H Z : P → ℝ} {u : ℝ}

theorem exists_excess (D₀ : S.Offset) {c : Q → ℝ} (mem : c ∈ S.cone) (n : Set.Ioi (0 : ℝ≥0) → ℕ) : ∃ D₁ : S.Excess, ∀ D ∈ S.cone, D₀.square D ≤ D₁.square D ∧
    ∀ x : ℝ, (∀ ε, x ≤ (1 + ε.1) * D₀.square (D + n ε • c)) → x ≤ D₁.square D := by
  let O (ε : Set.Ioi (0 : ℝ≥0)) := D₀.excess.shift (nsmul_mem mem (n ε))
  let term (D ε) := ε.1 * S.dot D D + (1 + ε.1) * (O ε).lower D
  have pos {D} (m : D ∈ S.cone) ε : 0 ≤ term D ε := by have := S.nonneg m m; have := (O ε).nonneg m; positivity
  have bound {D} (m : D ∈ S.cone) : BddBelow (.range (term D)) := ⟨0, Set.forall_mem_range.2 (pos m)⟩
  refine ⟨⟨fun D => S.dot D D + 2 * ⨅ ε, term D ε, (⨅ ε, term · ε), fun _ => le_rfl, fun m => le_ciInf (pos m), fun {D E} x y => ciInf_mono (bound x) fun ε => ?_, fun {ε} p => ?_,
    fun m => le_add_of_nonneg_right (mul_nonneg zero_le_two (le_ciInf (pos m)))⟩, fun D m => ?_⟩
  · have a := S.nonneg y x; have b := S.nonneg (S.congr (E := E) (add_mem y x)) y
    simp only [map_sub, LinearMap.sub_apply] at a b
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) ε.1.2) (mul_le_mul_of_nonneg_left ((O ε).mono x y) (by positivity))
  · let e : Set.Ioi (0 : ℝ≥0) := ⟨.mk ε p.le, p⟩; have k := nsmul_mem mem (n e); have := S.nonneg k k; have := D₀.nonneg k
    refine ⟨⟨(1 + ε) • (D₀.lin + S.dot (n e • c)), .mk ((1 + ε) * (D₀.lin (n e • c) + D₀.c + S.dot (n e • c) (n e • c))) (by positivity),
      fun m => mul_nonneg (by positivity) (add_nonneg (D₀.nonneg m) (S.nonneg k m))⟩, fun D m => (ciInf_le (bound m) e).trans_eq ?_⟩
    change ε * _ + (1 + ε) * (D₀.lin (D + _) + D₀.c + _ + _) = _ + ((1 + ε) * (D₀.lin D + S.dot _ D) + (1 + ε) * _); rw [map_add]; ring
  have key (x : ℝ) (h : ∀ ε, x ≤ (1 + ε.1) * D₀.square (D + n ε • c)) : x ≤ S.dot D D + 2 * ⨅ ε, term D ε := by
    linarith [le_ciInf (f := term D) (c := (x - S.dot D D) / 2) fun ε => by
      have le : D₀.square (D + n ε • c) ≤ _ := (O ε).le D
      linear_combination h ε / 2 + (1 + ε.1 : ℝ) / 2 * le + (ε.1 : ℝ) / 2 * S.nonneg m m]
  refine ⟨key _ fun ε => ?_, key⟩
  have k := nsmul_mem mem (n ε); have a := S.nonneg m m; have b := D₀.nonneg m
  refine (le_mul_of_one_le_left (by unfold Surface.Offset.square; positivity) (le_add_of_nonneg_right ε.1.2)).trans (mul_le_mul_of_nonneg_left ?_ (add_nonneg zero_le_one ε.1.2))
  simp only [Surface.Offset.square, map_add, LinearMap.add_apply]; linarith [S.nonneg m k, S.nonneg k m, S.nonneg k k, D₀.nonneg k]

def widen {r} {D₀ D₁ : S.Excess} {𝓐} (B : Boxes.Rows S r D₀ 𝓐) (le : ∀ D ∈ S.cone, D₀.square D ≤ D₁.square D) : Boxes.Rows S r D₁ 𝓐 :=
  { B with small m := (B.small m).trans (by have := B.pos; grw [le _ m]) }

variable (π : Boxes.Link S X)

def spanRows {V : FormsAsCovers.Bound.Flat.Values} {N : Type} [AddCommGroup N] [Module V.R N] (w : X.self.flat.Fn →+* Module.End V.R N) (Y : Submodule V.R N) {D₁ : S.Excess} (cv : IsConvex g) (pos : 0 < u)
    (size : ∀ D ∈ S.cone, 𝔤 (LatticeTranslates.spanned X.self.wide w Y (g + π.pull D)) ⊥ ∈ Set.Icc (.ofReal (u * S.dot D D / 2)) (.ofReal (u * D₁.square D / 2))) :
    Boxes.Rows S d D₁ (Boxes.space V (w.comp π.j)) :=
  let row (D) := LatticeTranslates.spanned X.self.wide w Y (g + π.pull D)
  have keeps {E s} (m : s ∈ X.self.wideSec (π.pull E)) D : (row D).map (w s) ≤ row (D + E) :=
    Submodule.map_le_iff_le_comap.2 (LatticeTranslates.spanned_keeps (wide_congr m (by rw [map_add]; module)))
  { row, u, pos
    mono _ _ l := LatticeTranslates.spanned_mono (add_le_add le_rfl (π.mono l))
    keeps D m s := keeps (π.sec m s) D
    large m := (size _ m).1.trans (Boxes.length_eq ..).ge
    small m := (Boxes.length_eq ..).trans_le (size _ m).2
    skoda {D U W} m x y := by
      simp only [row, map_add, map_nsmul, π.sup]
      exact (Long.spanned_skoda (W := π.pull U ⊔ π.pull W) (A := π.pull U ⊔ π.pull W - π.pull U) (κ := π.pull U ⊔ π.pull W - π.pull W) (isConvex_congr (isConvex_add₂ cv (π.convex m)))
        (isConvex_congr (π.convex x)) (isConvex_congr (π.convex y)) (by rw [← sub_sup, sub_self])).trans (by apply sup_le_sup <;> exact LatticeTranslates.spanned_mono (le_of_eq (by module)))
    axes {L} m := by
      obtain ⟨x, mem, sum⟩ := Wild.Base.exists_axes X.self (π.convex m)
      refine ⟨(w <| x ·), fun i _ => ((x i).2.comm _).map w, fun i _ => ((x i).2.comm _).map w, fun i => keeps (mem i), fun E e l D _ v k => ?_⟩
      obtain ⟨b, p, eq⟩ := sum (π.convex e) (X.self.wide.one (by simpa only [map_zero, map_add, map_nsmul] using π.mono l))
      rw [← show ∑ i, w (x i) (w (b i) v) = v by simpa using congr(w $eq v)]
      exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem (keeps (by simpa only [map_add, map_nsmul] using! p i) D ⟨v, k, rfl⟩)) }

variable [NeZero d] {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t : ℝ} (f : ScaledKernel κ t)

variable (H Z) in
structure IsOld (D A e : P → ℝ) : Prop where
  eq : A + t • e = t • D
  old : IsConvex A
  lines : e ∈ B.cone
  full : Rk (κ.S.gen (t • D)) ⊥ ≤ Rk (κ.S.gen A) ⊥
  pos : Rk (κ.S.gen A) ⊥ ≠ 0
  slopes : HasSlopes A H f Z

variable {f}

set_option maxHeartbeats 800000 in
theorem exists_rows [Fintype J] {D g A e : J → P → ℝ} {c B'} (t0 : 0 < t) (cv : IsConvex H) (large : IsLarge H) (shares : Shares B' κ.S) (nonneg : ∀ E ∈ B.cone, 0 ≤ E ∧ E ∈ B'.cone)
    (base : ∀ G ∈ S.cone, π.pull G ∈ B'.cone) (below : IsConvex Z ∧ c ∈ S.cone ∧ Z ∈ Set.Icc 0 (π.pull c)) (k : ∀ j, IsOld H Z f (D j + g j) (A j) (e j)) (room : ∀ j, HasRoom (D j) H)
    (slow : ∀ j, IsConvex (g j)) (D₀ : S.Offset) : ∃ D₁ : S.Excess, (∀ G ∈ S.cone, D₀.square G ≤ D₁.square G) ∧
      ∀ (j) {N : Native X} {Γ ρ a b u} (M : N.Limit) [Faithful M] (L : (native f M.host).Limit) [Faithful L], Boxes.IsFree N Γ ρ → IsConvex a → IsLarge a → HasRoom b H →
        IsFinite (A := M.host) f (M.hull (Γ a) b) → D₀.Fits (X.vol <| a + b + e j + π.pull ·) u → ∃ R : Boxes.Rows S d D₁ (Boxes.space ⟨L.R⟩ (L.w.comp π.j)),
          R.row = (L.hull (cover f M.host (t • D j) (M.hull (Γ a) b)) <| g j + π.pull ·) ∧ R.u = (Rk (κ.S.gen (A j)) ⊥).toReal * (ρ * u) := by
  have lines j := nonneg _ (k j).lines
  choose r rank using fun j => WithTop.ne_top_iff_exists.1 (κ.free.finite (k j).old)
  replace rank j : Rk (κ.S.gen (A j)) ⊥ = (r j : ℝ≥0) := (rank j).symm
  have r0 j : 0 < r j := ENNReal.coe_pos.1 (rank j ▸ (k j).pos.pos)
  choose n upper using fun j (ε : Set.Ioi (0 : ℝ≥0)) => (k j).slopes.exists_offset t0 cv large (room j) (slow j) (k j).eq (k j).old (lines j).2 shares below.1 (lines j).1 (mul_pos (r0 j) ε.2)
  obtain ⟨D₁, above⟩ := exists_excess D₀ below.2.1 fun ε => Finset.univ.sup (n · ε)
  refine ⟨D₁, fun G m => (above G m).1, fun j N Γ ρ a b u M _ L _ free first big low fin fits => ?_⟩
  replace fits := fits.mul free.pos fun _ _ => rfl; have u0 := fits.1; specialize r0 j
  have size {G} (m : G ∈ S.cone) : 𝔤 (M.hull (Γ a) (b + (e j + π.pull G))) ⊥ = .ofReal (ρ * X.vol (a + b + e j + π.pull G)) := by
    simp only [free.size_hull M first big (isConvex_add₂ (low.convex cv) (B'.convex (add_mem (lines j).2 (base G m)))), add_assoc]
  generalize ρ * u = w at *
  refine ⟨spanRows π (V := ⟨L.R⟩) L.w (L.lim (cover f M.host (t • D j) (M.hull (Γ a) b))) (u := r j * w) (slow j) (by positivity) fun G m => ⟨?_, ?_⟩, rfl, by rw [rank]; rfl⟩
  · have hull := isHull M (Γ a) 0 Wild.Base.convex_zero; simp only [zero_add] at hull
    refine le_trans ?_ (hull.le_size t0 cv large (room j) (slow j) (k j).eq (k j).old (lines j).2 shares fin L low (base G m) ((size m).trans_ne ENNReal.ofReal_ne_top))
    rw [mul_assoc, mul_div_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, rank]
    exact mul_le_mul_right ((ENNReal.ofReal_le_ofReal (fits.2 G m).1).trans (size m).ge) _
  have each (ε : Set.Ioi (0 : ℝ≥0)) : 𝔤 (L.hull (cover f M.host (t • D j) (M.hull (Γ a) b)) (g j + π.pull G)) ⊥ ≤
      .ofReal (r j * w / 2 * ((1 + ε.1) * D₀.square (G + Finset.univ.sup (n · ε) • c))) := by
    have more := add_mem m (nsmul_mem below.2.1 (Finset.univ.sup (n · ε)))
    refine (upper j ε M _ b L low fin _ (base G m)).trans ((mul_le_mul' (add_le_add_left ((k j).full.trans (rank j).le) _)
      (le_trans (Gauge.mono_left _ (LatticeTranslates.spanned_mono ?_)) ((size more).trans_le (ENNReal.ofReal_le_ofReal (fits.2 _ more).2)))).trans_eq ?_)
    · simp only [map_add, map_nsmul, ← add_assoc]
      exact add_le_add_right ((nsmul_le_nsmul_right below.2.2.2 _).trans (nsmul_le_nsmul_left (below.2.2.1.trans below.2.2.2) (Finset.le_sup (f := (n · ε)) (Finset.mem_univ j)))) _
    rw [← ENNReal.coe_add, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]; congr 1; push_cast; ring
  have top := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (each ⟨1, Set.mem_Ioi.2 one_pos⟩)
  have le := (above G m).2 (_ / (r j * w / 2)) fun ε => (div_le_iff₀' (by positivity)).2 <| ENNReal.toReal_le_of_le_ofReal (by
    have more := add_mem m (nsmul_mem below.2.1 (Finset.univ.sup (n · ε)))
    have := S.nonneg more more; have := D₀.nonneg more; unfold Surface.Offset.square; positivity) (each ε)
  exact (ENNReal.ofReal_toReal top).ge.trans (ENNReal.ofReal_le_ofReal (((div_le_iff₀' (by positivity)).1 le).trans_eq (by ring)))

end FormsAsCovers.Summit.Far.Second
