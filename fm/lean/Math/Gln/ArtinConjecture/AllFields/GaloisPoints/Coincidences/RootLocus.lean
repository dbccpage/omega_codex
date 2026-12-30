import Gln.ArtinConjecture.AllFields.GaloisPoints.Coincidences.IndependentCoincidences
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
noncomputable section
namespace ArtinAllFields.Gal.GaloisCoincidences
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {J : Finset F.Prime} {v : F.Prime}
  {i l : Fin (n + 1)} {z : Point (Y n b S)}
  {α : Root F n}

variable (α z) in
structure IsGen : Prop where
  zero : I0 n b S ≤ z.ker
  root : (upt n b S).rootIdeal α ≤ z.ker
  dim : expectedDimension n S < z.dim + (α.v.place.locDeg F.G + 2)

theorem map_root (h : S ≤ T) : ((upt n b T).rootIdeal α).map (lower n b h) = (upt n b S).rootIdeal α := by
  rw [← universalPoint_map_lower n b h]
  simp only [GPt.rootIdeal, Ideal.map_span, Set.image_union, Set.image_image, GPt.δ_map, GPt.loc_map, map_sub]; rfl

theorem tangentDim_at (hp : (p : Y n b S) ∈ z.ker) (h : S ≤ T) (dp : T.IsDeep) {X X'} (hX : X ⊆ lower n b h '' X') :
    (z.at h).tangentDim X' + expectedDimension n S ≤ z.tangentDim X + expectedDimension n T := by
  obtain ⟨s, hs, c⟩ := exists_ker_lower (n := n) (b := b) h dp
  have := Point.tangentDim_le_union (p := p) (z := z.at h) (by simpa using hp) X' s
  suffices (z.at h).tangentDim (X' ∪ s) ≤ z.tangentDim X by omega
  have := finite_Der hp X
  choose σ hσ using lower_surjective (n := n) (b := b) h
  have key (d : Der (z.f.comp (lower n b h)) (X' ∪ s)) {a c} (e : lower n b h a = c) : d.1 (σ c) = d.1 a := by
    have m : σ c - a ∈ Ideal.span (s : Set (Y n b T)) := by simp [← hs, hσ, e]
    rw [← sub_eq_zero, ← d_sub d.2]
    generalize σ c - a = x at m
    induction m using Submodule.span_induction with
    | mem x m => exact d.2.2.2 x (.inr m)
    | zero => exact d_zero d.2
    | add x y _ _ a c => simp [d.2.1, a, c]
    | smul r x m a => simp [d.2.2.1, a, show lower n b h x = 0 from hs.ge m]
  let j : Der (z.f.comp (lower n b h)) (X' ∪ s) →ₗ[z.k] Der z.f X := ⟨⟨fun d => ⟨fun a => d.1 (σ a),
    fun a c => (key d (by simp [hσ])).trans (d.2.1 _ _),
    fun a c => (key d (a := σ a * σ c) (by simp [hσ])).trans (by simp [d.2.2.1, hσ]),
    fun a m => let ⟨x, m, e⟩ := hX m; (key d e).trans (d.2.2.2 x (.inl m))⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact j.finrank_le_finrank_of_injective fun d d' e => Subtype.ext (funext fun a =>
    (key d rfl).symm.trans ((congrArg (·.1 (lower n b h a)) e).trans (key d' rfl)))

theorem rk_le (h : F.IsBase (n + 1) b.A) (ne : i ≠ l) (L : Lin F n) (r : ℕ)
    (st : ∀ S (z : Point (Y n b S)), I0 n b S ≤ z.ker → (upt n b S).rootIdeal α ≤ z.ker → Steady L z)
    (H : ∀ᶠ S in big F, Clean n b S → ∀ z : Point (Y n b S), IsGen z α → r < rk L i l z →
      (∃ β ∈ z.arrowsWith i l (L.u z.pt), β.1 ∉ z.own i l) ∧ ∃ γ, IsMate L i l z γ) :
    ∀ᶠ S in big F, ∀ z : Point (Y n b S), IsGen z α → rk L i l z ≤ r := by
  refine (principleY (n := n) (b := b) (wildLev F) (fun T z => (upt n b T).rootIdeal α ≤ z.ker ∧ r < rk L i l z) (fun _ => rk L i l)
    (α.v.place.locDeg F.G + 2) (fun S => openOn_and (openOn_rk L i l r) _) (fun _ => openOn_rk L i l)
    (fun S T l d z h0 => by rw [rk_at h0 l d, root_le_at]; exact (⟨·, le_rfl⟩)) ?_).mono
    fun T H z g => not_lt.1 fun c => (H (wildLev_le T) z g.zero ⟨g.root, c⟩).not_gt g.dim
  filter_upwards [eventually_clean h, H] with S cl H _ z h0 B e
  obtain ⟨⟨β, hβ, new⟩, γ⟩ := H cl z ⟨h0, B.1, e⟩ B.2
  have := h.deg_le _ α.wild
  have f := (cl.free z (h0 p_mem_I0)).resolve_right (by omega)
  have := (f.root cl.toOk α B.1 (by omega)).1
  have C := core cl.toOk h0 f.spans (r := Unit) (fun _ => i) (fun _ => l) (decide (l < i))
    (fun _ => by simp [Out]; omega) (fun _ => L) (fun _ => β) (fun _ => hβ)
    (fun _ a m => by_contra fun c => new ((Submodule.smul_mem_iff _ c).1 (by simpa [Pi.smul_def] using m))) fun _ => γ
  filter_upwards [C, eventually_deep] with T C dp ST y le y0 By e
  have a := C ST y le y0 (fun _ => st _ _ (y0.trans le) (By.1.trans le)) (fun _ => e) ((upt n b T).rootIdeal α) By.1
    fun d hd _ => fib_root (y0.trans le) hd (By.1.trans le)
  have := tangentDim_at (h0 p_mem_I0) ST dp (X := (upt n b S).rootIdeal α ∪ ts n b S) (X' := (upt n b T).rootIdeal α ∪ ts n b T) (by
    rw [Set.image_union]
    exact Set.union_subset_union (fun x m => (Ideal.mem_map_iff_of_surjective _ (lower_surjective ST)).1 ((map_root ST).ge m))
      (Set.range_subset_iff.2 fun j => ⟨_, ⟨j, rfl⟩, lower_t ..⟩))
  rw [Fintype.card_unit] at a; omega

theorem adj_root : adj α.k α.i = 1 := if_pos (root_adj α).symm

namespace IsGen
variable (g : IsGen z α) (cl : Clean n b S)
include g cl

theorem free : IsFree ∅ z :=
  (cl.free z (g.zero p_mem_I0)).resolve_right (by have := cl.base.deg_le _ α.wild; have := g.dim; omega)

theorem ne (w : Wild v) (ne : i ≠ l) (h : v = α.v → ¬ (i = α.i ∧ l = α.k ∨ i = α.k ∧ l = α.i)) :
    ∃ g ∈ Dec v, z.pt.δ v i g ≠ z.pt.δ v l g := by
  obtain ⟨-, only, ind, -⟩ := (g.free cl).root cl.toOk α g.root (by have := g.dim; omega)
  by_contra! H
  have : z.pt.Rel v (rootVec i l) := fun x hx _ => by
    rw [Fintype.prod_eq_mul i l ne fun m a => by simp [rootVec, a], H x hx]
    simp [rootVec, ne, ne.symm, (specialFibreEquations_pt g.zero).δ, (specialFibreEquations_pt g.zero).ne]
  by_cases e : v = α.v
  · obtain ⟨m, hm⟩ := (only _).1 (e ▸ this)
    have a : i = α.i ∨ i = α.k := by by_contra! c; simpa [rootVec, ne, c] using congrFun hm i
    have c : l = α.i ∨ l = α.k := by by_contra! c; simpa [rootVec, ne.symm, c] using congrFun hm l
    exact h e (by omega)
  · simpa [rootVec, ne] using congrFun (ind v w e _ this) i

theorem three : 3 ≤ rk (std F α.k α.i) α.k α.i z ∧
    (rk (std F α.k α.i) α.k α.i z ≤ 3 → ∀ β ∈ z.arrows α.k α.i, β.1 ∈ z.own α.k α.i) := by
  have Z := specialFibreEquations_pt g.zero
  have : FiniteDimensional z.k (z.arrows α.k α.i) := finite g.zero (std F α.k α.i) _ _
  have ev : (0, Pi.single α.v 1) ∈ z.arrows α.k α.i := ⟨by simp, .const 0, by simp, by simp, fun v _ x hx => by
    by_cases e : v = α.v
    · simp [Z.ratio_eq.2 (root_χ g.zero g.root (e ▸ hx)).symm]
    · simp [e], fun v c => Pi.single_eq_of_ne (by rintro rfl; exact c ⟨α.wild, root_up α⟩) _⟩
  let x : Fin 3 → z.arrows α.k α.i := ![⟨_, cobd_mem_arrows g.zero _ _⟩, ⟨_, entry_mem_arrows g.zero (root_adj α).symm⟩, ⟨_, ev⟩]
  suffices li : LinearIndependent z.k x by
    refine ⟨li.fintype_card_le_finrank, fun le β hβ => ?_⟩
    obtain ⟨a, H⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
      ((li.span_eq_top_of_card_eq_finrank (li.fintype_card_le_finrank.antisymm le)).ge (Submodule.mem_top (x := ⟨β, hβ⟩)))
    rw [Fin.sum_univ_three] at H
    rw [← show a 0 • (x 0).1.1 + a 1 • (x 1).1.1 + a 2 • (0 : F.G → z.k) = β.1 from congrArg (·.1.1) H, smul_zero, add_zero]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨(root_adj α).symm, rfl⟩)))
  refine Fintype.linearIndependent_iff.2 fun a H => ?_
  rw [Fin.sum_univ_three] at H
  let e (i l) : Mat n z.k →ₗ[z.k] z.k := Matrix.entryLinearMap _ _ i l
  have : a 0 • (e α.k α.k - e α.i α.i) + a 1 • e α.k α.i = 0 := LinearMap.ext_on (g.free cl).spans (by
    rintro _ ⟨y, -, rfl⟩
    have : a 0 * (z.pt.χ α.k y * z.pt.χ α.i y⁻¹ - 1) + a 1 * ((z.pt.x y).y α.k α.i * z.pt.χ α.i y⁻¹) + a 2 * 0 = 0 := congrArg (·.1.1 y) H
    show a 0 * (z.pt.χ α.k y - z.pt.χ α.i y) + a 1 * (z.pt.x y).y α.k α.i = 0
    exact mul_right_cancel₀ (Z.ne α.i y⁻¹) (by linear_combination this - a 0 * Z.inv α.i y))
  have a0 : a 0 = 0 := by simpa [e, root_ne α, (root_ne α).symm] using LinearMap.congr_fun this (Matrix.single α.k α.k 1)
  have a1 : a 1 = 0 := by simpa [e, a0] using LinearMap.congr_fun this (Matrix.single α.k α.i 1)
  have a2 : a 2 = 0 := by simpa [x, a0, a1] using congrArg (·.1.2 α.v) H
  intro s; fin_cases s <;> assumption

theorem mate : ∃ γ, IsMate (std F α.k α.i) α.k α.i z γ :=
  exists_mate cl.deep g.zero (fun v w u => g.ne cl w (root_ne α) fun e => by
    rw [e, root_up, decide_eq_decide] at u; have := root_ne α; omega) (by have := (g.three cl).1; rw [corank_eq, adj_root]; omega)

theorem entry : ∃ x ∈ Dec α.v, z.pt.entry α.i α.k x ≠ 0 := by
  obtain ⟨-, -, -, x, hx, -, ne⟩ := (g.free cl).root cl.toOk α g.root (by have := g.dim; omega)
  exact ⟨x, hx, mul_ne_zero (by rwa [(specialFibreEquations_pt g.zero).loc _ _ _ _ (root_not_out α)] at ne) ((specialFibreEquations_pt g.zero).ne _ _)⟩
end IsGen

variable (α) in
def upd (L : Lin F n) : Lin F n :=
  ⟨fun P => Function.update ((std F α.k α.i).u P) α.v (L.u P α.v), fun P f v g => by by_cases e : v = α.v <;> simp [e, Lin.map]⟩

variable (h : F.IsBase (n + 1) b.A) (α)
include h

theorem rk_other (ne : i ≠ l) (o : ¬ (i = α.i ∧ l = α.k ∨ i = α.k ∧ l = α.i)) :
    ∀ᶠ S in big F, ∀ z : Point (Y n b S), IsGen z α → rk (std F i l) i l z ≤ 1 + adj i l :=
  rk_le h ne _ _ (fun _ _ h0 _ => steady_std h0) (.of_forall fun S cl z g lt =>
    ⟨exists_new g.zero _ ∅ (fun v _ w _ => std_ne g.zero (g.ne cl w ne fun _ => o)) lt,
      exists_mate cl.deep g.zero (fun v w _ => g.ne cl w ne.symm fun _ => by tauto) (by rw [corank_eq]; omega)⟩)

theorem rk_root : ∀ᶠ S in big F, ∀ z : Point (Y n b S), IsGen z α → rk (std F α.k α.i) α.k α.i z ≤ 3 :=
  rk_le h (root_ne α).symm _ _ (fun _ _ h0 _ => steady_std h0) (.of_forall fun S cl z g lt =>
    ⟨exists_new g.zero _ {α.v} (fun v m w _ => std_ne g.zero (g.ne cl w (root_ne α).symm fun e => by simp [e] at m))
      (by rwa [adj_root]), g.mate cl⟩)

theorem eventually_rank_update_le_two (L : Lin F n) (H : ∀ S (z : Point (Y n b S)), I0 n b S ≤ z.ker → (upt n b S).rootIdeal α ≤ z.ker →
      IsLoc α.v (Y n b S) (fun _ => 1) (L.u z.pt α.v) ∧ (IsGen z α → Clean n b S → ∃ g ∈ Dec α.v, L.u z.pt α.v g ≠ 0) ∧
      ∀ J, ∀ d ∈ (upt n b S).fib z.f J, ∃ c, ∀ g ∈ Dec α.v, d.1 (L.u (upt n b S) α.v g) = L.u z.pt α.v g * c) :
    ∀ᶠ S in big F, ∀ z : Point (Y n b S), IsGen z α → rk (upd α L) α.k α.i z ≤ 2 := by
  have here {R} [CommRing R] (P : GPt F n R) : (upd α L).u P α.v = L.u P α.v := Function.update_self ..
  have off {R} [CommRing R] (P : GPt F n R) {v} (e : v ≠ α.v) : (upd α L).u P v = (std F α.k α.i).u P v := Function.update_of_ne e ..
  refine rk_le h (root_ne α).symm _ _ (fun S z h0 r J d hd v w => ?_) ((rk_root α h).mono fun S le cl z g lt => ?_)
  · rcases eq_or_ne v α.v with rfl | e
    · rw [here, here]; exact (H S z h0 r).2.2 J d hd
    · rw [off _ e, off _ e]; exact steady_std h0 J d hd v w
  obtain ⟨loc, ne, -⟩ := H S z g.zero g.root
  replace loc : IsLoc α.v (Y n b S) (z.pt.ratio α.k α.i) (L.u z.pt α.v) :=
    ⟨loc.cont, fun x hx => by rw [(specialFibreEquations_pt g.zero).ratio_eq.2 (root_χ g.zero g.root hx).symm]; exact loc.mul x hx⟩
  obtain ⟨β, hβ, new⟩ := exists_new (i := α.k) (l := α.i) g.zero (upd α L) ∅ (fun v _ w _ => by
    rcases eq_or_ne v α.v with rfl | e
    · rw [here]; exact ne g cl
    · rw [off _ e]; exact std_ne g.zero (g.ne cl w (root_ne α).symm (absurd · e))) (by rwa [adj_root])
  obtain ⟨γ, hγ⟩ := g.mate cl
  obtain ⟨ρ, o⟩ := exists_opp g.zero α.k α.i
  have ⟨b1, b2, b3, b4, b5, b6⟩ := hβ
  have s : β.2 α.v ≠ 0 := fun s => new ((g.three cl).2 (le z g) β ⟨b1, b2, b3, b4, fun v w x hx => (b5 v w x hx).trans (by
    rcases eq_or_ne v α.v with rfl | e
    · simp [s]
    · rw [off _ e]; rfl), b6⟩)
  have sum := o.sum_localProduct_eq_zero (isCoc o.eq b1 b2 b3) (isCoc o.eq' hγ.1.1 hγ.1.2.1 hγ.1.2.2.1)
  rw [Finset.sum_eq_single_of_mem α.v (α.wild.mem S) fun v m e => (em _).elim
      (fun w => by rw [localProduct_congr (b5 v w), off _ e]; exact hγ.orth ..)
      fun w => localProduct_eq_zero_of_slope cl.deep g.zero (root_ne α).symm hγ.mem m w (isLoc hβ) (b4 v),
    o.localProduct_mul_const loc (isLoc hγ.mem) (here z.pt ▸ b5 α.v ⟨α.wild, root_up α⟩), mul_eq_zero_iff_right s] at sum
  refine ⟨⟨β, hβ, new⟩, γ, hγ.mem, hγ.new, fun v c => ?_⟩
  rcases eq_or_ne v α.v with rfl | e
  · rw [here, o.localProduct_mul_const loc (isLoc hγ.mem) fun _ _ => rfl, sum, zero_mul]
  · rw [off _ e]; exact hγ.orth ..

theorem rk_hilbert : ∀ᶠ S in big F, ∀ z : Point (Y n b S), IsGen z α →
    finrank z.k (z.arrowsWith α.k α.i (Function.update (fun _ g => z.pt.ratio α.k α.i g - 1) α.v (z.pt.entry α.i α.k))) ≤ 2 :=
  eventually_rank_update_le_two α h ⟨fun P _ => P.entry α.i α.k, fun P f _ => entry_map P f _ _⟩ fun S z h0 r =>
    have e := entry_mem_arrows h0 (root_adj α)
    ⟨⟨e.2.1, fun x hx y => (e.1 x y).trans (by rw [(specialFibreEquations_pt h0).ratio_eq.2 (root_χ h0 r hx)])⟩, IsGen.entry,
      fun _ _ hd => ⟨_, fun _ => fib_entry h0 hd r⟩⟩

theorem rk_sigma : ∀ᶠ S in big F, ∀ z : Point (Y n b S), IsGen z α →
    finrank z.k (z.arrowsWith α.k α.i (Function.update (fun _ g => z.pt.ratio α.k α.i g - 1) α.v (sigma F z.k))) ≤ 2 := by
  refine eventually_rank_update_le_two α h ⟨fun _ _ => sigma F _, fun _ f _ _ => (map_natCast f _).symm⟩ fun S z h0 r => ?_
  have : CharP z.k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using h0 p_mem_I0)
  have e (g) : sigma F z.k g = ZMod.castHom dvd_rfl z.k (F.σ g) := ZMod.natCast_val _
  have c : Continuous F.dε := ((by fun_prop : Continuous fun x : ℤ_[p] => 1 + F.q * x).isClosedEmbedding
    fun _ _ e => mul_left_cancel₀ F.cast_q_ne_zero (add_left_cancel e)).continuous_iff.2
      ((Units.continuous_val.comp ((eps p).continuous.comp continuous_subtype_val)).congr F.ε_eq)
  refine ⟨⟨((IsCont.padic (I0_le_max p_mem_I0) (algebraMap _ (Y n b S)) c).algebraMap z.k).congr fun g => ?_,
    fun x _ y => by simp only [e, S.σ_mem.1, map_add, one_mul]⟩,
    fun _ _ => (h.f1 _ α.wild).imp fun g a => ⟨a.1, (e g).trans_ne ((map_ne_zero _).2 a.2)⟩, fun J d hd => ⟨0, fun g _ => ?_⟩⟩
  · obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.1 (PadicInt.maximalIdeal_eq_span_p.le (PadicInt.toZMod_spec (F.dε g)))
    rw [sub_eq_iff_eq_add.1 hx, ← ZMod.natCast_val]
    simp only [map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, zero_add]; rfl
  · simp only [← snd_dual hd.1, sigma, map_natCast, TrivSqZeroExt.snd_natCast, mul_zero]

end ArtinAllFields.Gal.GaloisCoincidences
