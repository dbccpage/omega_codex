import Gln.GaussianModel.Arakelov.Lattices.LatticesInSpace
import Gln.GaussianModel.Arakelov.Lattices.LengthDensities
import Gln.GaussianModel.Arakelov.Lattices.KernelCokernelMass

noncomputable section
namespace Arakelov.Lattice
open GaussianVarieties Setting Ground GaussianFoundations GaussianFoundations.Sheaf Function
open Filter (atTop)
open AdditiveSheafSize (total region)
open scoped ENNReal
variable [Ground] {ι κ J J' V V' : Type} [AddCommGroup V] [Module Tame V] [AddCommGroup V'] [Module Tame V'] {μ : AdditiveSheafSize} {r : ℝ≥0∞}

section
variable [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} {f : (ι → Tame) →ₗ[Tame] V} {g : (κ → Tame) →ₗ[Tame] V} {N P : Lat V} {Γ : L.Sheaf (ι ⊕ κ)}

abbrev Relates (P : Lat V) (Γ : L.Sheaf (ι ⊕ κ)) (f : (ι → Tame) →ₗ[Tame] V) (g : (κ → Tame) →ₗ[Tame] V) : Prop := Has P Γ (g ∘ₗ ofIntMatrix .snd - f ∘ₗ ofIntMatrix .fst)

theorem Relates.has_iff (h : Relates P Γ f g) (l : P ≤ N) : Has N (Γ.map .fst) f ↔ Has N (Γ.map .snd) g := by
  simp only [has_map]; exact ⟨fun k => by simpa using k.add (h.mono l), fun k => by simpa using k.sub (h.mono l)⟩

theorem Has.exists_relates (h : Has ((ofSheaf F).push f ⊔ P) G g) : ∃ Γ, Relates P Γ f g ∧ Γ.map .fst ≤ F ∧ Γ.map .snd = G := by
  obtain ⟨_, _, Y, m, k, l⟩ := has_iff.1 h
  obtain ⟨_, ⟨x, a, rfl⟩, y, b, e⟩ := Submodule.mem_sup.1 k
  obtain ⟨_, ⟨n, i, rfl⟩, d⟩ := a Y
  refine ⟨Y.map (n.pair m) ⊓ G.comap .snd, .anti inf_le_left (has_map.2 ((has_on Y b).congr fun u t => ?_)), ?_, ?_⟩
  · have : f (x.on Y u) + y.on Y u = g (m.app u) := congr(($e).on Y u).trans (piece_on t)
    simp [← this, d u t]
  · grw [inf_le_left, Lin.Sub.map_map]; exact Into.le ⟨by simpa using i.1⟩
  · rw [Lin.Sub.map_inf_comap, inf_eq_right]; exact l.trans fun _ => by simp

theorem exists_relates (l : (vectors (sat G)).map g ≤ (vectors (sat F)).map f) : ∃ Γ, Relates ⊥ Γ f g ∧ Γ ≤ F.prod G ∧ sat G ≤ sat (Γ.map .snd) := by
  obtain ⟨Z, k, Y, b, z, -, e⟩ := exists_fg_of_le_map (f := ofIntMatrix .snd) (V := ⊥) (U := vectors (sat (F.prod G)) ⊓ (g ∘ₗ ofIntMatrix .snd - f ∘ₗ ofIntMatrix .fst).ker)
    (fg_vectors (isBundle_sat G)) fun v h => have ⟨u, k, e⟩ := l ⟨v, h, rfl⟩
      Submodule.mem_sup_left ⟨Sum.elim u v, ⟨fun w => by rw [show sat (F.prod G) = (sat F).prod (sat G) by simp]; exact Lin.Sub.mem_prod.2 ⟨k w, h w⟩, by simp [e]⟩, by simp⟩
  obtain ⟨A, a, rfl⟩ := exists_vectors z
  have s : sat (sheaf A ⊓ F.prod G) = A := by rw [Hom.map_inf, sat_sheaf a, inf_eq_left, ← vectors_le_iff a]; exact k.trans inf_le_left
  refine ⟨sheaf A ⊓ F.prod G, .zero fun u m => (k (s ▸ m)).2, inf_le_right, ?_⟩
  rwa [Hom.map_map, s, ← vectors_le_iff (isBundle_sat G), vectors_map _ a, ← sup_bot_eq (Submodule.map ..), ← bot_unique b]
end

def basic : Lat (J →₀ Tame) := Sieve.lat {
  maps _ := { carrier := {f | ∀ᶠ s : Finset J in atTop, ∃ m, emb (within s) ∘ₗ ofIntMatrix m = f}, zero_mem' := .of_forall fun _ => ⟨0, LinearMap.ext (by simp)⟩
              add_mem' h k := (h.and k).mono fun _ ⟨⟨m, e⟩, n, d⟩ => ⟨m + n, LinearMap.ext (by simp [← e, ← d])⟩
              neg_mem' h := h.mono fun _ ⟨m, e⟩ => ⟨-m, LinearMap.ext (by simp [← e])⟩ }
  comp {_ _ _ _ _ _ n} _ _ h := h.mono fun _ ⟨m, e⟩ => ⟨m.comp n, LinearMap.ext (by simp [← e])⟩ }

def lat (U : Submodule Tame (J →₀ Tame)) : Lat (J →₀ Tame) := basic ⊓ inside U

variable [Fintype ι] {U U' X : Submodule Tame (J →₀ Tame)} {P : Lat (J →₀ Tame)} {A : L.Sub ι} {e : ι ↪ J} {F : L.Sheaf ι}

@[gcongr] theorem lat_mono (l : U' ≤ U) : lat U' ≤ lat U := inf_le_inf_left _ (inside_mono l)
@[simp] theorem lat_top : lat (J := J) ⊤ = basic := by simp [lat]
theorem lat_inf : lat (U ⊓ U') = lat U ⊓ inside U' := by simp only [lat, inside_inf, inf_assoc]

theorem has_basic : Has basic F (emb e) := Sieve.has _ <| (Filter.eventually_ge_atTop (Finset.univ.map e)).mono fun s l =>
  ⟨.comp (.pull (within s)) (.extend e), LinearMap.ext fun u => by
    rw [← emb_coords (e := within s) (u := emb e u) fun j n => emb_of_ne u fun i k => n ⟨e i, l (by simp)⟩ k, LinearMap.comp_apply]
    congr 1; ext1 j
    by_cases! h : ∃ i, e i = j
    · obtain ⟨i, h⟩ := h; simp [← h, e.injective.extend_apply]
    · simp [emb_of_ne _ h, h]⟩

theorem has_lat (l : block e (sat F) ≤ U) : Has (lat U) F (emb e) := has_basic.inf (has_inside.2 (Submodule.map_le_iff_le_comap.1 l))

theorem gauge_lat_le (h : ∀ (s : Finset J) A, Bdl A → block (within s) A ≤ U → μ.piece (sheaf A) (emb (within s)) P ≤ r) : μ.gauge (lat U) P ≤ r :=
  μ.gauge_le fun _ _ X x k => by
    obtain ⟨_, i, e⟩ := k.1 X
    obtain ⟨s, m, rfl⟩ := Filter.Eventually.exists i
    grw [μ.piece_congr e, ← μ.piece_map, μ.piece_mono (le_sheaf_sat _)]
    exact h s _ (isBundle_sat _) (Submodule.map_le_iff_le_comap.2 (has_inside.1 (has_map.2 ((has_on X k.2).congr e))))

theorem gauge_block (a : Bdl A) : μ.gauge (lat (block e A)) P = μ.piece (sheaf A) (emb e) P := by
  refine le_antisymm (gauge_lat_le fun s B b l => ?_) (μ.le_gauge (has_lat (by rw [sat_sheaf a])))
  have k : (sheaf B).map (.comp (.pull e) (.extend (within s))) ≤ sheaf A := by
    rw [le_sheaf_iff a, Hom.map_map, sat_sheaf b, ← space_coords b, space_le_iff ((fg_block b).map _)]
    exact Submodule.map_le_iff_le_comap.2 (l.trans (Submodule.map_le_iff_le_comap.2 fun _ => by simp))
  grw [← μ.piece_mono k, μ.piece_map]
  refine μ.piece_congr fun u h => ?_
  obtain ⟨v, -, t⟩ := l ⟨u, sat_sheaf b ▸ h, rfl⟩
  refine t.symm.trans (congrArg _ (funext fun i => ?_))
  rw [← emb_apply (e := e) v, t]
  simp only [ofInts_apply, Mat.comp_app, Mat.pull_app, Mat.extend_app]
  by_cases! h : ∃ j, within s j = e i
  · obtain ⟨j, h⟩ := h; rw [← h, (within s).injective.extend_apply, emb_apply]
  · rw [emb_of_ne _ h, extend_apply' _ _ _ (not_exists.2 h)]; rfl

theorem gauge_lat_iSup : μ.gauge (lat U) (⨆ X : {X // height.Part U X}, lat X.1) = 0 := le_zero_iff.1 <| gauge_lat_le fun _ _ a l =>
  by rw [← gauge_block a, μ.gauge.eq_zero]; exact le_iSup (fun X : {X // height.Part U X} => lat X.1) ⟨_, fg_block a, l⟩

theorem directed_lat : Directed (· ≤ ·) fun X : {X // height.Part U X} => lat X.1 := fun X Y => ⟨⟨_, X.2.sup Y.2⟩, lat_mono le_sup_left, lat_mono le_sup_right⟩

theorem gauge_lat : μ.gauge (lat U) P = ⨆ X : {X // height.Part U X}, μ.gauge (lat X.1) P := by
  rw [← μ.gauge.iSup_left directed_lat]
  exact le_antisymm (by grw [μ.gauge.triangle, gauge_lat_iSup, zero_add]) (μ.gauge.mono_left (iSup_le fun X => lat_mono X.2.2))

def vec : V →+ Pieces V := (piece (⊤ : L.Sheaf Unit)).comp (.mk' (LinearMap.smulRight (.proj ())) fun _ _ => LinearMap.ext (by simp))

@[simp] theorem lift_vec (g : V →ₗ[Tame] V') (v) : lift g (vec v) = vec (g v) := Pieces.ext fun _ => map_smul g ..

theorem gauge_basic (h : ∀ j, vec (.single j 1) ∈ P) : μ.gauge basic P = 0 := le_zero_iff.1 <| lat_top (J := J) ▸ gauge_lat_le fun s A _ _ => by
  refine (μ.piece_le ?_).trans (μ.self _).le
  rw [show emb (within s) = ∑ i : s, LinearMap.smulRight (.proj ()) (.single i.1 1) ∘ₗ ofIntMatrix (M := Tame) (.pull fun _ => i) from
    LinearMap.ext (by simp [emb, Fintype.linearCombination_apply])]
  exact .sum fun i _ => has_map.1 ((Has.of_mem (h i)).anti le_top)

def AdditiveSheafSize.integers (μ : AdditiveSheafSize) : Subring Tame where
  __ := (μ.gauge.closure (Arrows ∙ vec (1 : Tame))).toAddSubgroup.comap vec
  one_mem' := μ.gauge.le_closure _ (Submodule.mem_span_singleton_self _)
  mul_mem' {x y} h k := by
    have := ((μ.gauge.closed_closure _).comap (lift (.toSpanSingleton Tame _ y))).closure_eq.le (μ.gauge.closure_mono (by simpa using k) h)
    simpa using this

theorem vec_smul_mem {N : Lat V} (c : μ.gauge.Closed N) {x v} (h : x ∈ μ.integers) (k : vec v ∈ N) : vec (x • v) ∈ N := by
  simpa using (c.comap (lift (.toSpanSingleton Tame _ v))).closure_eq.le (μ.gauge.closure_mono (by simpa using k) h)

theorem vec_mem_basic {u : J →₀ Tame} (h : ∀ j, u j ∈ μ.integers) : vec u ∈ μ.gauge.closure basic := by
  rw [← u.sum_single, map_finsuppSum]
  refine Submodule.sum_mem _ fun j _ => ?_
  change vec (Finsupp.single j (u j)) ∈ _
  rw [← Finsupp.smul_single_one]
  refine vec_smul_mem (μ.gauge.closed_closure _) (h j) (μ.gauge.le_closure _ fun _ _ => Sieve.exists_on _ ?_)
  classical
  exact (Filter.eventually_finset_mem_atTop j).mono fun s m => ⟨.extend fun _ => ⟨j, m⟩, LinearMap.ext fun u => by
    simp only [LinearMap.comp_apply, emb, Fintype.linearCombination_apply]
    rw [Fintype.sum_eq_single ⟨j, m⟩ fun k n => by simp [extend_def, n.symm]]; simp [extend_def]⟩

theorem gauge_integral {f : (J →₀ Tame) →ₗ[Tame] J' →₀ Tame} (h : ∀ j j', f (.single j 1) j' ∈ μ.integers) : μ.gauge (basic.push f) basic = 0 := by
  rw [← μ.gauge.closure_right, μ.gauge.map_left]
  exact gauge_basic fun j => by simpa using vec_mem_basic (h j)

theorem ideal_le_dom [Fintype κ] {g : L.Map ι κ} {D E} (p : 0 ≤ D) (q : 0 ≤ E) (m : g.Mor 0 fun _ => D - E) :
    (ideal D).pow ι ≤ (sheaf g.graph ⊓ ((ideal E).pow κ).comap .snd).map .fst := by
  have h := Core.height_sheaf_inf_box (V := Sum.elim (fun _ : ι => D) fun _ : κ => E) (by simp [p, q]) m.bundle_graph₃
  have d := (Lin.Map.Mor.add_const m (-D)).deg_eq
  rw [show (Sum.elim (fun i => (0 : ι → L.Div) i + -D) fun _ : κ => D - E + -D) = fun i => -Sum.elim (fun _ => D) (fun _ => E) i by ext1 (_ | _) <;> simp; abel] at d
  rw [d, show box _ = ((ideal E).pow κ).comap .snd ⊓ ((ideal D).pow ι).comap .fst by ext; simp [and_comm], ← inf_assoc, ← height_map_eq (f := .fst), Lin.Sub.map_inf_comap] at h
  · exact inf_eq_right.1 (eq_of_le inf_le_right (by simp [sat_sheaf m.bundle_graph₃, sat_ideal]) (by simp [h, height_ideal p]))
  intro x k z
  have e : g.graph ⊓ .ker .fst = ⊥ := bot_unique fun y ⟨a, b⟩ => by
    replace b : (fun i => y (.inl i)) = 0 := by simpa using b
    replace a := Lin.Map.mem_graph.1 a
    rw [b, map_zero] at a
    exact Lin.Sub.mem_bot.2 (funext (Sum.rec (congrFun b) (congrFun a.symm)))
  have : sheaf g.graph ⊓ .ker .fst = ⊥ := sat_eq_bot.1 (by simpa [sat_sheaf m.bundle_graph₃] using e)
  exact Lin.Sub.mem_bot.1 (this.le ⟨k.1.1, by simpa using z⟩)

theorem Poles.has {f : (J →₀ Tame) →ₗ[Tame] J' →₀ Tame} {D} (p : Poles D f) : Has basic ((ideal D).pow ι) (f ∘ₗ emb e) := by
  classical
  obtain ⟨t, C, -, c⟩ := (eventually_block (Submodule.fg_range (f ∘ₗ emb e))).exists
  obtain ⟨g, k⟩ : ∃ g, f ∘ₗ emb e = emb (Lattice.within t) ∘ₗ g := ⟨coords (Lattice.within t) ∘ₗ f ∘ₗ emb _, LinearMap.ext fun u => by
    obtain ⟨v, -, e⟩ := c.ge ⟨u, rfl⟩
    rw [LinearMap.comp_apply (emb _), LinearMap.comp_apply (coords _), ← e, coords_emb v]⟩
  have m : (mapOf g).Mor 0 fun _ => D := .of_entries (a := fun j i => toMap (g (Pi.single i 1) j).val) (fun j i => by
    have := congr($k (Pi.single i 1) (Lattice.within t j))
    rw [LinearMap.comp_apply (emb _), emb_apply] at this
    rw [← this]; simpa [emb, Tame.Within] using! p.within (e i) j) (mapOf_apply g)
  refine .anti ((ideal_le_dom (g := mapOf g) p.1 le_rfl (by simpa)).trans (Lin.Sub.map_mono _ inf_le_left))
    ((Relates.has_iff (g := emb (Lattice.within t)) (.zero fun u h => ?_) le_rfl).2 has_basic)
  have : g (Mat.fst.app u) = Mat.snd.app u := ev_ext fun w => by rw [← mapOf_ev, ev_app, ev_app]; simpa using Lin.Map.mem_graph.1 (sat_sheaf m.bundle_graph₃ ▸ mem_vectors.1 h w)
  simp only [k, LinearMap.sub_apply, LinearMap.comp_apply, ofInts_apply, this, sub_self]

theorem Poles.gauge_le {f : (J →₀ Tame) →ₗ[Tame] J' →₀ Tame} {D} (p : Poles D f) (U W) :
    total.gauge ((lat U).push f) (basic ⊔ inside W) ≤ .ofReal (ddeg D) * rank (U.map f) W := by
  rw [total.gauge.map_left, rank.map_left]
  refine gauge_lat_le fun s A a l => ENNReal.le_of_forall_pos_le_add fun ε e _ => ?_
  obtain ⟨δ, d, small⟩ := ENNReal.exists_pos_mul_lt (ENNReal.ofReal_ne_top (r := ddeg D)) (b := ε) (by simpa using e.ne')
  obtain ⟨Z, k, z, r⟩ := exists_kernel (fg_block (e := Lattice.within s) a) (W.comap f) d.ne'
  obtain ⟨B, b, ba, rfl⟩ := exists_block z (k.trans inf_le_left)
  have h : Has (basic ⊔ inside W) (sheaf A ⊓ (ideal D).pow s ⊔ sheaf B) (f ∘ₗ emb (Lattice.within s)) := ((p.has.anti inf_le_right).mono le_sup_left).sup
    ((has_inside.2 (by rw [sat_sheaf b]; exact fun u m => (k ⟨u, m, rfl⟩).2)).mono le_sup_right)
  grw [← small, ← l, mul_comm δ, ← mul_add, ← r, total.piece_le (has_pull.2 h), AdditiveSheafSize.total_of (by simp [sat_ideal]), rank_block a b, ← ENNReal.ofReal_mul (divisor_degree_nonneg p.1)]
  have := height_sup_add_inf (sheaf A ⊓ (ideal D).pow s) (sheaf B)
  rw [inf_right_comm, inf_eq_right.2 (sheaf_mono a ba), height_inf_ideal p.1 a, height_inf_ideal p.1 b, height_sheaf b] at this
  rw [len_of_ge (sup_le inf_le_left (sheaf_mono a ba)), height_sheaf a, exc, sup_eq_left.2 ba]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Arakelov.Lattice
