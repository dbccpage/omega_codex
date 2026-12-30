import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Lifts.ConstantCorner
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Lifts.Blocks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.KernelFormula

noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety FormsAsCovers.Summit.Diagonal FormsAsCovers.Summit.Diagonal.Pairing FormsAsCovers.Summit.Far.Line Finset
open Grand.Limit (Divisors IsConvex)
open Words (length)
open Submodule (map_le_iff_le_comap mem_sup_left mem_sup_right)

variable {P P' K Ψ V : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] [Fintype V] {S : Pairing X'}
  {ℓ : Link X X'} {Λ : Degrees K Ψ} {δ : ℓ.Lowering S Λ} {D₀ : P → ℝ} {E : Diagonal.Base X'} {c : (P' → ℝ) → ℝ → E.cone} (𝓢 : S.Scene c) [Algebra ℚ 𝓢.R] [RamanujanBound.BigLength 𝓢.R]
  {H : (Summit.convex P).Convex}

theorem keeps_sup {R N : Type} [Ring R] [AddCommGroup N] [Module R N] {U V : Submodule R N} {f : Module.End R N} (a : U ≤ U.comap f) (b : V ≤ V.comap f) : U ⊔ V ≤ (U ⊔ V).comap f :=
  sup_le (fun _ m => mem_sup_left (a m)) fun _ m => mem_sup_right (b m)

abbrev valuesOf : FormsAsCovers.Bound.Flat.Values := { R := 𝓢.R }

variable (ℓ) in
abbrev IsBlur (M : Sheet 𝓢.T.A X H (valuesOf 𝓢)) (μ : X.self.Fn →+* X.self.Fn) (J : Site ↪ Site) (𝓐 : Set S.E) : Prop :=
  M.Movable X.self.C (Module.toModuleEnd 𝓢.R (S := S.E) _) (S.x.comp ℓ.fn) ((S.x.comp ℓ.fn).toRingHom.comp μ) J 𝓐

variable {𝓢} {M : Sheet 𝓢.T.A X H (valuesOf 𝓢)} {μ : X.self.Fn →+* X.self.Fn} {𝓐 : Set S.E} {θ : X.self.Cˣ} {Y Z : Submodule 𝓢.R 𝓢.N}

section
variable {deg : V → P → ℝ} {cv : ∀ v, IsConvex (deg v + D₀)} (b : (δ.lattices cv).Basis) (v : V)

variable (𝓢) in
def coords : 𝓢.N →ₗ[𝓢.R] Fin b.n → 𝓢.T.A := .pi fun i => b.coord 𝓢 (v, i)

abbrev unfilled (Y : Submodule 𝓢.R 𝓢.N) := 𝓢.G (b.corners 𝓢 Y) (Y.map (.pi (b.coord 𝓢)))

theorem gauge_coords : 𝓢.G (.pi .univ fun _ => (closedRow 𝓢 ((deg v + D₀) ∘ ℓ.fst) Y).map (𝓢.T.act (cst S ℓ b.e))) (Y.map (coords 𝓢 b v)) ≤ unfilled b Y := by
  classical
  refine le_trans ?_ (𝓢.G.map_le (.funLeft 𝓢.R _ (Prod.mk v)) ..)
  rw [← Submodule.map_comp]
  exact 𝓢.G.mono_left fun x m => ⟨fun p => if p.1 = v then x p.2 else 0, fun p _ => by dsimp only; split_ifs with e; exacts [e ▸ m _ trivial, zero_mem _], by ext; simp⟩

variable {b} (h : IsBlur ℓ 𝓢 M μ b.J 𝓐) (undo : ∀ f ∈ 𝓐, SemiconjBy (cst S ℓ θ) (moveHom b.J f) f) (a : Deg H)
include undo

theorem keeps_back {W} (s : IsStable ℓ 𝓢 𝓐 W) {k} (comm : ∀ f ∈ 𝓐, Commute (cst S ℓ k) (moveHom b.J f)) {x : 𝓢.T.A} (m : cst S ℓ θ • x ∈ W) : cst S ℓ θ • cst S ℓ k • x ∈ W :=
  Set.mem_of_eq_of_mem (show _ = cst S ℓ (θ * k * θ⁻¹) • cst S ℓ θ • x by simp only [smul_smul, ← map_mul, Units.inv_mul_cancel_right]) <| s _ (fun f i => by
    simp only [map_mul]; exact ((undo f i).mul_left (comm f i)).mul_left (SemiconjBy.units_inv_symm_left (a := .map (cst S ℓ).toMonoidHom θ) (undo f i))) m

include h

theorem gauge_onto (same : 𝓢.G = length (valuesOf 𝓢)) : letI R := (h.corner undo b.off b.n).row a
    𝓢.G R.hi (Y.map (coords 𝓢 b v) ⊔ R.lo) ≤ .ofReal (b.n * ‖b.e‖) * 𝓢.G (M.row a).hi (closedRow 𝓢 ((deg v + D₀) ∘ ℓ.fst) Y ⊔ (M.row a).lo) + unfilled b Y := by
  obtain ⟨T, count, lies⟩ := Sheet.exists_sites h.countable
  let φ := (Module.toModuleEnd 𝓢.R (S := S.E) 𝓢.T.A).comp (S.x.comp ℓ.fn).toRingHom
  have full {W} (s : IsStable ℓ 𝓢 𝓐 W) : Far.IsFull X.self.C φ (b.J '' T) (W.comap (𝓢.T.act (cst S ℓ θ))) := fun k l _ =>
    keeps_back undo s fun f m => Sheet.Movable.commute (c := S.x.comp ℓ.fn) l (lies f m)
  have away : Lies (b.J '' T)ᶜ b.e := b.off.mono (Set.compl_subset_compl.2 (Set.image_subset_range ..))
  have lo : IsStable ℓ 𝓢 𝓐 (M.row a).lo := fun _ k => (h.stable a k).lo
  have onto := (θ.isUnit.map (cst S ℓ)).smul_bijective (β := 𝓢.T.A)
  have back (U W : Submodule 𝓢.R 𝓢.T.A) : 𝓢.G (U.comap (𝓢.T.act (cst S ℓ θ))) (W.comap (𝓢.T.act (cst S ℓ θ))) = 𝓢.G U W := by
    rw [← 𝓢.G.map_left, Submodule.map_comap_eq_of_surjective onto.2]
  have fin : 𝓢.G (M.row a).hi (closedRow 𝓢 ((deg v + D₀) ∘ ℓ.fst) Y ⊔ (M.row a).lo) ≠ ⊤ := same ▸ ne_top_of_le_ne_top (M.row a).finite ((length _).anti_right le_sup_right)
  have size := (back ..).trans_ne fin
  have cut := Sheet.real_cut (𝒱 := valuesOf 𝓢) (full (W := (M.row a).hi) fun _ k => (h.stable a k).hi) (full (W := closedRow 𝓢 ((deg v + D₀) ∘ ℓ.fst) Y ⊔ (M.row a).lo) fun k c =>
    keeps_sup (shut_le_comap_act_cst 𝓢 k _ _) (lo k c)) (count.image _) (same ▸ size) away
  rw [← same, Gauge.real, Gauge.real, back] at cut
  replace cut := congrArg ENNReal.ofReal cut
  rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_toReal fin,
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top size (𝓢.G.mono_left (map_le_iff_le_comap.2 (full (fun _ k => (h.stable a k).hi) _ away))))] at cut
  grw [← gauge_coords b v, ENNReal.ofReal_mul (by simp), mul_assoc, ← cut, ENNReal.ofReal_natCast, ← nsmul_eq_mul, ← Fin.sum_const, ← 𝓢.G.pi, same]
  refine (length_via _).trans (add_le_add le_rfl (le_trans (Gauge.mono_left _ fun x m => ?_) (length_sup _)))
  choose y i z j sum using fun i => Submodule.mem_sup.1 (m.2 i trivial)
  have inv (x : 𝓢.T.A) : cst S ℓ θ • cst S ℓ θ⁻¹.1 • x = x := by rw [smul_smul, ← map_mul]; simp
  refine (Submodule.sub_mem_iff_left _ (y := fun k => cst S ℓ b.e • cst S ℓ θ⁻¹.1 • y k) (mem_sup_left fun k _ => ⟨_, shut_le_comap_act_cst 𝓢 _ _ _ (i k), rfl⟩)).1 (mem_sup_right fun k _ => ?_)
  have fix : cst S ℓ b.e • x k = x k := by obtain ⟨w, -, (e : cst S ℓ b.e • w = _)⟩ := m.1 k trivial; rw [← e, smul_smul, ← map_mul, b.idem]
  have := keeps_back undo lo (k := b.e) (x := x k - cst S ℓ θ⁻¹.1 • y k) (fun _ _ => b.commute_cut _) (by rw [smul_sub, inv]; exact eq_sub_of_add_eq' (sum k) ▸ j k)
  rwa [smul_sub, fix] at this

theorem gauge_ker (same : 𝓢.G = length (valuesOf 𝓢)) {W} (s : IsStable ℓ 𝓢 𝓐 W) (sub : Z ≤ b.rows 𝓢 Y) (fin : 𝓢.G (closedRow 𝓢 ((deg v + D₀) ∘ ℓ.fst) Y) ⊥ ≠ ⊤) :
    letI R := closedRow 𝓢 ((deg v + D₀) ∘ ℓ.fst)
    𝓢.G (b.rows 𝓢 Y ⊓ b.pull 𝓢 θ v (M.row a).lo) (b.rows 𝓢 Y ⊓ b.pull 𝓢 θ v W ⊔ Z) ≤ .ofReal (b.n * ‖b.e‖) * 𝓢.G (R Y ⊓ (M.row a).lo) (W ⊔ R Z) + unfilled b Z := by
  have big : IsStable ℓ 𝓢 𝓐 (closedRow 𝓢 ((deg v + D₀) ∘ ℓ.fst) Y ⊓ (M.row a).lo) := fun k c _ m => ⟨shut_le_comap_act_cst 𝓢 k _ _ m.1, (h.stable a c).lo m.2⟩
  have key := b.gauge_pull_le 𝓢 h.countable undo big (W' := closedRow 𝓢 ((deg v + D₀) ∘ ℓ.fst) Y ⊓ (M.row a).lo ⊓ (W ⊔ closedRow 𝓢 ((deg v + D₀) ∘ ℓ.fst) Z))
    (fun k c _ m => ⟨big k c m.1, keeps_sup (s k c) (shut_le_comap_act_cst 𝓢 k _ _) m.2⟩) inf_le_left
    (ne_top_of_le_ne_top fin (𝓢.G.mono_left inf_le_left)) v
  rw [← b.rank, same] at key
  grw [← gauge_coords b v, same, inf_sup_assoc_of_le _ sub]
  refine (length_via _).trans (add_le_add ((Gauge.mono_left _ ?_).trans (key.trans (mul_le_mul' le_rfl (length_on fun _ => And.intro)))) ?_)
  · exact fun x m => (Submodule.mem_iInf _).2 fun i => ⟨shut_le_comap_act_cst 𝓢 _ _ _ ((Submodule.mem_iInf _).1 m.1 (v, i)), (Submodule.mem_iInf _).1 m.2 i⟩
  refine le_trans ?_ (length_sup (𝒱 := valuesOf 𝓢) (.pi .univ fun _ => W.comap (𝓢.T.act (cst S ℓ θ))))
  refine le_trans (length_on fun x m i => ⟨m.1.1, ?_⟩) ((Gauge.map_left _ (coords 𝓢 b v) ..).ge.trans (Gauge.mono_left _ (map_le_iff_le_comap.2 fun x m => ?_)))
  · obtain ⟨_, ⟨z, m, rfl⟩, w, i, sum⟩ := Submodule.mem_sup.1 i
    obtain rfl := (eq_sub_of_add_eq' sum).trans (map_sub ..).symm
    exact (Submodule.sub_mem_iff_left _ (mem_sup_right m)).1 (mem_sup_left ((Submodule.mem_iInf _).2 (i · trivial)))
  choose w i z j sum using fun i => Submodule.mem_sup.1 ((Submodule.mem_iInf _).1 m.2 i).2
  refine (Submodule.sub_mem_iff_left _ (y := fun k => cst S ℓ b.e • cst S ℓ θ⁻¹.1 • z k) (mem_sup_left fun k _ => ⟨_, shut_le_comap_act_cst 𝓢 _ _ _ (j k), rfl⟩)).1 (mem_sup_right fun k _ => ?_)
  have := keeps_back undo s (k := b.e) (x := b.coord 𝓢 (v, k) x - cst S ℓ θ⁻¹.1 • z k) (fun _ _ => b.commute_cut _)
    (by rw [smul_sub, smul_smul, ← map_mul, θ.mul_inv, map_one, one_smul]; exact eq_sub_of_add_eq (sum k) ▸ i k)
  rwa [smul_sub, b.cut_coord] at this

end

variable {deg : Fin 6 × V → P → ℝ} {cv : ∀ v, IsConvex (deg v + D₀)} (b : (δ.lattices cv).Basis)

variable (𝓢) in
def onTwist (t : Fin 6) (L : List (X.self.Fn × X'.self.Fn)) : Module.End 𝓢.R 𝓢.N := ∑ j, b.poly 𝓢 (t, j) (2, j) L

theorem row_onTwist {t L} (m : ∀ j, ∀ p ∈ L, p.1 ∈ secs X (deg (2, j) - deg (t, j))) (j) :
    (∑ s, b.base 𝓢 (b.act (s, j) (s, j) 1)) * onTwist 𝓢 b t L = b.poly 𝓢 (t, j) (2, j) L := by
  classical
  have key v i : b.base 𝓢 (b.act v v 1) * b.poly 𝓢 (t, i) (2, i) L = if v = (2, i) then b.poly 𝓢 (t, i) (2, i) L else 0 := by
    refine (List.sum_map_mul_left ..).symm.trans ?_
    simp only [← mul_assoc, ← map_mul]
    split_ifs with e
    · exact congrArg _ (List.map_congr_left fun p k => congrArg (b.base 𝓢 · * _) (e ▸ (b.frame.mul (2, i) 1 (m i p k)).trans (congrArg _ (one_mul _))))
    simp [-map_mul, show ∀ s, b.act v v 1 * b.act (t, i) (2, i) s = 0 from fun s => b.frame.orth _ _ s 1 e]
  simp [onTwist, sum_mul_sum, key, ite_and]

variable {b} {ι : Type} [Nonempty P] [Fintype ι] [DecidableEq ι] [NeZero d'] {f : Line.Product ι X X'} {H' : (Summit.convex P').Convex} {k : f.lines.Fits H H'} {Λ' : Degrees K Ψ}
  {deg' : V → Deg H} {F : Λ'.Frame fun v w => sectionsOfDegree X H (deg' w - deg' v)} {h : Deg H'} {n N : ℕ} {ρ : Ray n deg' (k.mid h) F} {φ : Ψ →+* Module.End 𝓢.R 𝓢.N}
  {q : S.Rule} {α : Type} [Fintype α] [DecidableEq α] {rel : α → S.E} {L : S.E → List (X.self.Fn × X'.self.Fn)} {G G' : Block α → Submodule 𝓢.R 𝓢.N} {W : Submodule 𝓢.R 𝓢.T.A} {e : NNReal}

variable (b q rel L G G' W e θ Y Z) in
structure IsSpelt (j : V) (R : Words.Pair 𝓢.T.A (valuesOf 𝓢)) : Prop where
  finite : 𝓢.G (closedRow 𝓢 ((deg (0, j) + D₀) ∘ ℓ.fst) Y) ⊥ ≠ ⊤
  le : closedRow 𝓢 ((deg (0, j) + D₀) ∘ ℓ.fst) Y ≤ R.hi ∧ W ⊔ closedRow 𝓢 ((deg (0, j) + D₀) ∘ ℓ.fst) Z ≤ R.lo
  hi : .ofReal (b.n * ‖b.e‖) * 𝓢.G R.hi (closedRow 𝓢 ((deg (0, j) + D₀) ∘ ℓ.fst) Y ⊔ R.lo) + unfilled b Y ≤ e
  lo : .ofReal (b.n * ‖b.e‖) * 𝓢.G (closedRow 𝓢 ((deg (0, j) + D₀) ∘ ℓ.fst) Y ⊓ R.lo) (W ⊔ closedRow 𝓢 ((deg (0, j) + D₀) ∘ ℓ.fst) Z) + unfilled b Z ≤ e
  formula : ∃ U, (∀ g, U ≤ G (.rel g)) ∧ 𝓢.G (b.rows 𝓢 Y ⊓ b.pull 𝓢 θ (0, j) W) (b.formula 𝓢 q L (1, j) (0, j) (2, j) U) ≤ e
  lifts : 𝓢.G (G .main ⊓ ((⨆ g, (G (.rel g)).map (b.poly 𝓢 (1, j) (2, j) (L (rel g)))) ⊔ G' .top).comap (b.poly 𝓢 (0, j) (2, j) (L q.den)))
    (b.pull 𝓢 θ (0, j) W ⊔ b.rows 𝓢 Z) ≤ e

set_option maxHeartbeats 800000 in
theorem spells (blur : IsBlur ℓ 𝓢 M μ b.J 𝓐) (undo : ∀ f ∈ 𝓐, SemiconjBy (cst S ℓ θ) (moveHom b.J f) f) (same : 𝓢.G = length (valuesOf 𝓢)) (stable : IsStable ℓ 𝓢 𝓐 W) (le : N ≤ n)
    (all : q.B = .range rel)
    (main : G .main ∈ Set.Icc Y (b.rows 𝓢 Y)) (sub : G .sub ∈ Set.Icc Z (b.rows 𝓢 Z ⊓ G .main))
    (top : G .main ≤ (G .top).comap (onTwist 𝓢 b 0 (L q.den)) ∧ ∀ g, G (.rel g) ≤ (G .top).comap (onTwist 𝓢 b 1 (L (rel g))))
    (letters : ∀ j, (∀ p ∈ L q.den, p.1 ∈ secs X (deg (2, j) - deg (0, j))) ∧ ∀ g, ∀ p ∈ L (rel g), p.1 ∈ secs X (deg (2, j) - deg (1, j)))
    (frame : ∀ ⦃i j s⦄, s ∈ sectionsOfDegree X H (deg' j - deg' i) → letI a := φ (F.act i j s); a = ∑ t, b.base 𝓢 (b.act (t, i) (t, j) (μ s)) ∧ (∀ t, μ s ∈ secs X (deg (t, j) - deg (t, i))) ∧
      G .main ≤ (G .main).comap a ∧ G' .top ≤ (G' .top).comap a ∧ Commute (onTwist 𝓢 b 0 (L q.den)) a ∧ ∀ g, Commute (onTwist 𝓢 b 1 (L (rel g))) a)
    (rows : ∀ j ∈ Icc 1 N, IsSpelt θ Y Z b q rel L G G' W e (ρ.row j) (M.row (k.mid (j • h)))) :
    Spells (onTwist 𝓢 b 0 (L q.den)) (fun g => onTwist 𝓢 b 1 (L (rel g))) ρ φ N (e + e) (blur.corner undo b.off b.n) G G' fun j => coords 𝓢 b (0, ρ.row j) := by
  classical
  have on {j} (m : j ∈ Icc 1 N) : Ray.IsAt n (k.mid h) j (k.mid (j • h)) := Ray.isAt ((mem_Icc.1 m).2.trans le)
  have pull v a : ((blur.corner undo b.off b.n).row a).lo.comap (coords 𝓢 b v) = b.pull 𝓢 θ v (M.row a).lo :=
    le_antisymm (le_iInf fun i _ m => m i trivial) fun _ m i _ => (Submodule.mem_iInf _).1 m i
  have dead (j : ℕ) (m : j ∈ Icc 1 N) : b.rows 𝓢 Z ≤ b.pull 𝓢 θ (0, ρ.row j) (M.row (k.mid ((j : ℕ) • h))).lo :=
    le_iInf fun i _ x => (rows j m).le.2 (mem_sup_right (shut_le_comap_act_cst 𝓢 _ _ _ ((Submodule.mem_iInf _).1 x (_, i))))
  refine ⟨sub.2.trans inf_le_right, top, fun j m => ⟨fun x y i _ => ⟨_, (rows j m).le.1 (shut_le_comap_act_cst 𝓢 _ _ _ ((Submodule.mem_iInf _).1 (main.2 y) (_, i))), b.cut_coord ..⟩,
    (sub.2.trans inf_le_left).trans ((dead j m).trans (pull ..).ge)⟩, fun {i j s} x y m => ?_, fun j m => ?_, fun j m => ?_⟩
  · obtain ⟨eq, mem, p₁, p₂, p₃, p₄⟩ := frame (ρ.act_mem (on x) (on y) m)
    refine ⟨p₁, p₂, p₃, p₄, fun v => funext fun t => ?_⟩
    change b.coord 𝓢 _ _ = moveHom b.J ((S.x.comp ℓ.fn) (μ s)) • b.coord 𝓢 _ _
    rw [eq, LinearMap.sum_apply, map_sum, moveHom_apply, ← map_move _ _ (map_smul (S.x.comp ℓ.fn))]
    simp [b.coord_act 𝓢 (mem _)]
  · rw [← same]
    exact (𝓢.G.anti_right (sup_le_sup_right (Submodule.map_mono main.1) _)).trans (((gauge_onto _ blur undo _ same).trans (rows j m).hi).trans (ENNReal.coe_le_coe.2 le_self_add))
  obtain ⟨U, inside, near⟩ := (rows j m).formula
  simp only [(frame (i := ρ.row j) (j := ρ.row j) ((sub_self (deg' _)).symm ▸ ρ.one)).1, map_one, row_onTwist b (letters · |>.1), fun g => row_onTwist (𝓢 := 𝓢) b (letters · |>.2 g), pull]
  constructor
  · rw [← same]
    exact ((𝓢.G.anti_right (sup_le (b.pull_mono 𝓢 (le_sup_left.trans (rows j m).le.2)) (dead j m))).trans (rows j m).lifts).trans (ENNReal.coe_le_coe.2 le_self_add)
  have first := (gauge_ker _ blur undo _ same stable ((sub.1.trans sub.2).trans (inf_le_right.trans main.2))
    (rows j m).finite).trans (rows j m).lo
  rw [same] at first near
  refine (Gauge.mono_left _ (inf_le_inf_right _ main.2)).trans ((Gauge.triangle ..).trans (add_le_add first (le_trans (Gauge.anti_right _ (sup_le_sup ?_ sub.1)) ((length_sup _).trans near))))
  exact Submodule.comap_mono (by rw [all, iSup_range]; exact iSup_mono fun g => Submodule.map_mono (inside g))

end FormsAsCovers.Summit.Far.Subquotient₃
