import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Graded.FiltrationStep

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Pairing

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Seeds Filter Topology
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal NNReal Pointwise

variable {P K : Type} [Divisors P] {d : ℕ} {X : Model P d} (S : Pairing X) [OpField K] [Consts K S.Φ] [Serves K S.Φ] {V : Set S.U} {t ε : ℝ}

local notation "𝔽" => X.self.Fn

def translatedRelation (h : 𝔽 →ₒ 𝔽) (l : List (𝔽 × 𝔽)) : S.E := (l.map fun p => S.y (h p.1) * S.x p.2).sum

structure IsGood (j : Site ↪ Site) (L : Set S.U) (s : Finset (List (𝔽 × 𝔽))) (ζ : ℝ≥0∞) (h : 𝔽 →ₒ 𝔽) (W W' : Submodule S.Φᵐᵒᵖ S.U) : Prop
    extends S.IsStep (range j) W W' where
  basis {ε : ℝ≥0∞} : ε ≠ 0 → ∃ b : S.Basis (range j) (L ∩ W) W', Rk W W' ≤ b.m / (b.n + 1) + ε
  rank_error_le : ∀ l ∈ s, Rk (W.map (S.act (move j (S.translatedRelation h l)))) W' ≤ (ζ + ‖residue l‖ₑ) * Rk W W'

variable {S} {C : S.Contacts} {F₀ : Set X.self.Fn} {β : Set (X.self.Fn →ₒ X.self.Fn)} {l : List (X.self.Fn × X.self.Fn)}

theorem IsGood.closure {j L s ζ h W W'} (k : S.IsGood j L s ζ h W W') : S.IsGood j L s ζ h (Rk.closure W) (Rk.closure W') := by
  refine ⟨k.toIsStep.closure, fun z => ?_, fun l m => by rw [Rk.closure_right, Rk.closure_right, Rk.map_left, Rk.closure_left, Rk.closure_left, ← Rk.map_left]; exact k.rank_error_le l m⟩
  obtain ⟨b, e⟩ := k.basis z
  exact ⟨{ b with mem l := (b.mem l).imp_right (Rk.le_closure W ·), le := b.le.trans (Rk.closure_right ..).ge }, by rwa [Rk.closure_left, Rk.closure_right]⟩

theorem _root_.FormsAsCovers.Summit.Diagonal.move_hom {F G : Type} [OpField F] [OpField G] (φ : F →ₒ G) (j a) : move j (φ a) = φ (move j a) := (map_move j φ (map_smul φ) a).symm

theorem _root_.FormsAsCovers.Summit.Diagonal.lies_range {F : Type} [OpField F] (j : Site ↪ Site) (a : F) : Lies (range j) (move j a) := image_univ ▸ lies_move _ (Nominal.lies _)

theorem _root_.FormsAsCovers.Summit.Diagonal.move_twice {F : Type} [OpField F] (i j : Site ↪ Site) (a : F) : move j (move i a) = move (i.trans j) a := by
  obtain ⟨T, c, l⟩ := exists_lies a
  obtain ⟨⟨g, x⟩, h, y⟩ := And.intro (Site.exists_extend c i.injective.injOn) (Site.exists_extend (c.image i) j.injective.injOn)
  rw [move_eq j (lies_move i l) y, move_eq i l x, ← mul_smul, move_eq _ l (g := h * g) (by simp_all)]

theorem move_slip_eq_sum (j h l) : move j (S.translatedRelation h l) = (l.map fun p => S.y (move j (h p.1)) * S.x (move j p.2)).sum := by
  rw [← moveHom_apply, translatedRelation, map_list_sum, List.map_map]; simp only [Function.comp_def, map_mul, moveHom_apply, move_hom]

theorem IsFree.move_slip_mem_ring (free : S.IsFree) (j h) (m : ∀ p ∈ l, p.2 ∈ allDegreeSections X) : move j (S.translatedRelation h l) ∈ S.ring :=
  move_slip_eq_sum (S := S) j h l ▸ list_sum_mem (List.forall_mem_map.2 fun p i => mul_mem (free.y_ring _) (x_mem (copy_mem_allDegreeSections _ (m p i))))

variable (S) in
theorem exists_letter (copy : ∀ γ : 𝔖, ∀ a ∈ F₀, γ • a ∈ F₀) (m : ∀ p ∈ l, p.1 ∈ F₀ ∧ p.2 ∈ allDegreeSections X) {ρ} (r : ρ ∈ allDegreeSections X) (j : Site ↪ Site) :
    ∃ a : Letter F₀, ‖a.sum‖ = ‖residue l * ρ‖ ∧ ∀ h, S.error h a = move (j.trans even) (S.translatedRelation h l) * S.x (move (j.trans even) ρ) := by
  choose D c k using fun i => mul_mem (m _ (l.get_mem i)).2 r
  obtain ⟨n, le⟩ := (eventually_all.2 fun i => eventually_le_majorant (c i)).exists
  refine ⟨⟨fun i => moveHom j (l.get i).1, fun i => moveHom j ((l.get i).2 * ρ), fun i => copy _ _ (m _ (l.get_mem i)).1, _, convex_majorant n,
    fun i => smul_mem_sections₃ _ (sections_mono₂ (le i) (k i))⟩, ?_, fun h => ?_⟩
  · simp only [Letter.sum, ← map_mul, ← map_sum, norm_hom, ← mul_assoc, ← Finset.sum_mul]; simp [Fin.sum_univ_fun_getElem l fun p => p.1 * p.2]
  · rw [← move_hom S.x, ← moveHom_apply, ← moveHom_apply, ← map_mul, moveHom_apply, ← move_twice, translatedRelation, ← Fin.sum_univ_fun_getElem, Finset.sum_mul, ← moveHom_apply j, map_sum]
    refine congrArg (move even) (Finset.sum_congr rfl fun i _ => ?_)
    simp only [map_mul, moveHom_apply, move_hom, mul_assoc, List.get_eq_getElem]

variable (S) in
def IsIdeal (A : Set Site) (W : Submodule S.Φᵐᵒᵖ S.U) : Prop := ∃ T ⊆ Aᶜ, T.Countable ∧ ∃ N, (∀ f ∈ N, Lies T f) ∧ S.ideal N = W

theorem IsIdeal.add {A W} {N : Set S.E} (fin : N.Finite) (h : ∀ f ∈ N, Lies Aᶜ f) : S.IsIdeal A W → S.IsIdeal A (S.ideal N ⊔ W) := by
  rintro ⟨U, b, d, M, k, rfl⟩
  have := fin.to_subtype
  obtain ⟨T, a, c, l⟩ := (lies_pi.2 fun f : N => h f f.2).exists_countable
  exact ⟨_, union_subset a b, c.union d, N ∪ M, fun f m => m.elim (l.apply ⟨f, ·⟩ |>.mono subset_union_left) (k f · |>.mono subset_union_right), ideal_union⟩

theorem Contacts.Point.exists_good (J : C.Point t) (free : S.IsFree) (plain : S.IsPlain K V) (pt : 0 ≤ t) {D} (cv : IsConvex D) {j : Site ↪ Site} (sub : range j ⊆ range even)
    {g : Finset S.E} (poly : ↑g ⊆ (S.poly D D : Set S.E)) (lies : ∀ f ∈ g, Lies (range odd \ J.T) f) {W U U'} (step : S.IsStep (range j) W U) (base : S.ideal J.N ≤ U)
    (top : S.IsIdeal (range j) W) (bot : S.IsIdeal (range j) U)
    (next : W = S.ideal g ⊔ U) (le : U ≤ U') {s : Finset _} {ζ h} {k : ℕ} (pk : k ≠ 0) (many : (k : ℝ≥0∞)⁻¹ ≤ ζ / 2) (mem : ∀ l ∈ s, ∀ p ∈ l, p.2 ∈ allDegreeSections X)
    (small : ∀ l ∈ s, ∃ ρ ∈ allDegreeSections X, .ofReal (1 - ‖ρ‖) ≤ ζ / 2 + ‖residue l‖ₑ ∧ (S.ideal g).map (S.act (move j (S.translatedRelation h l) * S.x (move j ρ))) ≤ U') :
    ∃ W' ≥ U, S.IsGood j ((S.poly D D : Set S.E) • S.lat (t • X.first)) s ζ h W W' ∧ Rk W U ≤ Rk W W' + k * Rk U' U := by
  have basis {W'} (o : S.IsIdeal (range j) W') (le : U ≤ W') {ε : ℝ≥0∞} (z : ε ≠ 0) :
      ∃ b : S.Basis (range j) ((S.poly D D : Set S.E) • S.lat (t • X.first) ∩ W) W', Rk W W' ≤ b.m / (b.n + 1) + ε := by
    obtain ⟨⟨T, x, cT, N, y, rfl⟩, T', x', cT', y'⟩ := And.intro o (lies_pi.2 fun f : g => lies f f.2).exists_countable
    obtain ⟨b, k⟩ := plain.exists_basis free sub (cT.union cT') (union_subset x ((x'.trans sdiff_subset).trans (disjoint_halves.mono_left sub).subset_compl_left))
      g.finite_toSet (N := N) (fun f m => m.elim (fun m => (y'.apply ⟨f, m⟩).mono (by simp)) (y f · |>.mono (by simp))) (convex_first X pt) z
    refine ⟨{ b with mem := fun p => ⟨smul_subset_smul_right poly (b.mem p), let ⟨_, x, u, y, e⟩ := b.mem p
      next.ge (Submodule.mem_sup_left (le_image x ⟨u, gen_le_all (convex_first X pt) (lat_subset y), e⟩))⟩ }, le_trans ?_ k⟩
    grw [next, le, Rk.sup_self, Rk.triangle (S.ideal g), J.ideal_le free fun f m => ⟨free.poly_mem cv (poly m), (lies f m).mono fun _ => And.right⟩, base.trans le,
      Rk.sup_self, zero_add]
  have keeps {W l} (o : S.Off (range j) W) (m : l ∈ s) := Submodule.map_le_iff_le_comap.2 (o.keeps (free.move_slip_mem_ring j h (mem l m)) (lies_range ..))
  obtain bad | good := le_total (Rk W U) (k * Rk U' U)
  · exact ⟨W, step.le, ⟨⟨le_rfl, by simp, step.top, step.top, fun _ _ _ _ => Rk.eq_zero le_sup_right⟩, basis top step.le,
      fun l m => (Rk.eq_zero (keeps step.top m)).trans_le bot_le⟩, le_add_left bad⟩
  refine ⟨U, le_rfl, ⟨step, basis bot le_rfl, fun l m => ?_⟩, le_self_add⟩
  obtain ⟨ρ, sec, large, small⟩ := small l m
  have rest := step.map_le free (j := moveHom j) (lies_range j) (fun c => by simp only [moveHom_apply, move_hom, plain.agree]) (fun _ => copy_mem_allDegreeSections _) sec
    (move j (S.translatedRelation h l))
  grw [large] at rest
  refine (Rk.triangle _ U' _).trans ((add_le_add ((Rk.anti_right (sup_le ?_ ((keeps step.bot m).trans le))).trans rest)
    ((ENNReal.mul_le_iff_le_inv (by simpa) (by simp)).1 good)).trans (by grw [many, ← add_mul, add_right_comm, ENNReal.add_halves]))
  rw [next, Submodule.map_sup, map_mul_act _ _ U]
  exact sup_le small ((Submodule.map_mono (Submodule.map_le_iff_le_comap.2 (step.bot.keeps (x_mem (copy_mem_allDegreeSections _ sec)) (S.x.lies_iff.2 (lies_range j ρ))))).trans
    ((keeps step.bot m).trans le))

set_option maxHeartbeats 400000 in
theorem Contacts.HasLayers.exists_flag (layers : C.HasLayers F₀ β) (free : S.IsFree) (plain : S.IsPlain K V) (tight : ∀ a ∈ F₀, IsTight a)
    (copy : ∀ γ : 𝔖, ∀ a ∈ F₀, γ • a ∈ F₀) (pt : 0 < t) (pos : 0 < ε) : ∃ D, IsConvex D ∧ ∀ (J : C.Point t) (s : Finset (List (𝔽 × 𝔽))),
      (∀ l ∈ s, ∀ p ∈ l, p.1 ∈ F₀ ∧ p.2 ∈ allDegreeSections X) → ∀ ζ ≠ 0, ∃ (j : Site ↪ Site) (n : ℕ) (W W' : ℕ → Submodule S.Φᵐᵒᵖ S.U) (h : ℕ → β),
        range j ⊆ range even ∧ S.all ≤ W 0 ∧ W 0 ≤ S.all ⊔ S.ideal J.N ∧ Antitone W ∧ S.ideal J.N ≤ W n ∧ (∀ i, W n ≤ W i ∧ S.Off (range j) (W i)) ∧
        (∀ i < n, W (i + 1) ≤ W' i ∧ S.IsGood j ((S.poly D D : Set S.E) • S.lat (t • X.first)) s ζ (h i) (W i) (W' i)) ∧
        Rk S.all (S.ideal J.N) ≤ ∑ i ∈ .range n, Rk (W i) (W' i) + 3 * .ofReal ε := by
  classical
  refine (layers t pt ε pos).imp fun D ⟨cv, layers⟩ => ⟨cv, fun J s mem ζ z => ?_⟩
  have cv₀ := convex_first X pt.le
  obtain ⟨⟨η, pη, layers⟩, k, many⟩ := And.intro (layers J) (ENNReal.exists_inv_nat_lt (ENNReal.half_pos z).ne')
  have pk : k ≠ 0 := by rintro rfl; simp at many
  obtain ⟨θ, pθ, few, tiny⟩ := ((((continuous_const_mul (s.card * k : ℝ)).tendsto' 0 0 (mul_zero _)).eventually_le_const pη).and
    ((ENNReal.continuous_ofReal.tendsto' 0 0 (by simp)).eventually_le_const (ENNReal.half_pos z))).exists_gt
  choose ρ sec near large using fun l : s => exists_exact (fun p m => (mem l l.2 p m).imp_left (tight _)) pθ
  choose a rank error using fun (l : s) c => exists_letter S copy (mem l l.2) (sec l) (copySites default c)
  obtain ⟨n, g, h, one, poly, lies, ⟨inner, last⟩, small⟩ := layers (.image (fun p : s × Fin k => a p.1 p.2) .univ) ((Finset.sum_image_le_of_nonneg fun _ _ => norm_nonneg _).trans
    ((Finset.sum_le_sum fun p _ => (rank ..).trans_le (near _)).trans (by simpa)))
  let j (c : ℕ) := (copySites default c).trans even
  have sub (c) : range (j c) ⊆ range even := range_subset_iff.2 fun _ => ⟨_, rfl⟩
  have ring (i) (l : i < n) (f) (m : f ∈ g i) : f ∈ S.ring ∧ Lies J.Tᶜ f := ⟨free.poly_mem cv (poly i l m), (lies i f m).mono fun _ => And.right⟩
  have on (h l c) : S.error h (a l c) ∈ S.ring ∧ Lies (range (j c)) (S.error h (a l c)) := error l c h ▸ ⟨mul_mem (free.move_slip_mem_ring _ _ (mem l l.2 · · |>.2))
    (x_mem (copy_mem_allDegreeSections _ (sec l))), (lying S.E _).mul_mem (lies_range ..) (S.x.lies_iff.2 (lies_range ..))⟩
  obtain ⟨W, eW⟩ : ∃ W : ℕ → _, ∀ i, W i = S.ideal (J.N ∪ ⋃ j ∈ Icc (min i n) n, g j) := ⟨_, fun _ => rfl⟩
  have anti : Antitone W := fun _ _ l => by rw [eW, eW]; gcongr S.ideal (_ ∪ ?_); exact biUnion_subset_biUnion_left (by gcongr)
  have base (i) : S.ideal J.N ≤ W i := eW i ▸ ideal_mono subset_union_left
  have next (i) (l : i < n) : W i = S.ideal (g i) ⊔ W (i + 1) := by
    rw [eW, eW, min_eq_left l.le, min_eq_left l, ← insert_Icc_add_one_left_eq_Icc l.le, biUnion_insert, union_left_comm, ideal_union]
  have top (i) : W i ≤ S.all ⊔ S.ideal J.N := by
    simp only [eW, ideal_union, ideal_iUnion]
    refine sup_le le_sup_right (le_sup_of_le_left (iSup₂_le fun j k => ?_))
    obtain rfl | l := k.2.eq_or_lt
    exacts [inner, iSup₂_le fun f m => Submodule.map_le_iff_le_comap.2 (ring j l f m).1]
  have odds (c i f m) := (lies i f m).mono (sdiff_subset.trans (disjoint_halves.mono_left (sub c)).subset_compl_left)
  have off (c i) : S.Off (range (j c)) (W i) := by
    rw [eW, ideal_union]; exact (J.off (sub c)).sup (.of_lies (iUnion₂_subset fun i _ => odds c i))
  have ideals (c i) : S.IsIdeal (range (j c)) (W i) := by
    rw [eW, ideal_union, sup_comm]
    exact .add ((finite_Icc ..).biUnion fun _ _ => toFinite _) (iUnion₂_subset fun i _ => odds c i) ⟨_, (disjoint_halves.mono (sub c) J.subset).subset_compl_left, J.countable, _, J.lies, rfl⟩
  let N (c i : ℕ) : Set S.E := range (fun l => S.error (h i) (a l c)) * g i
  let U (i c : ℕ) : Submodule S.Φᵐᵒᵖ S.U := c.rec (W (i + 1)) fun c U => S.ideal (N c i) ⊔ U
  have mono (i) : Monotone (U i) := monotone_nat_of_le_succ fun _ => le_sup_right
  have below (i V c) (x : W (i + 1) ≤ V) : (∀ b < c, S.ideal (N b i) ≤ V) → U i c ≤ V := c.rec (fun _ => x) fun c ih k => sup_le (k c (by lia)) (ih fun b _ => k b (by lia))
  have total : ∑ i ∈ .range n, Rk (U i k) (W (i + 1)) ≤ .ofReal ε := by
    refine (Finset.sum_le_sum fun i m => ?_).trans small
    rw [Finset.mem_range] at m
    rw [show S.ideal (J.N ∪ _) = W (i + 1) by rw [eW, min_eq_left m, Icc_add_one_left_eq_Ioc]]
    refine (Rk.mono_left ?_).trans ((Rk.closure_left ..).trans (Rk.sup_self ..)).le
    refine below i _ k (le_sup_right.trans (Rk.le_closure _)) fun c l => ?_
    refine (Rk.le_closure_iff.2 (J.ideal_le free (forall_mem_image2.2 (forall_mem_range.2 fun l f x => ⟨mul_mem (on ..).1 (ring i m f x).1,
      (lying S.E _).mul_mem ((on ..).2.mono (disjoint_halves.mono (sub c) J.subset).subset_compl_right) (ring i m f x).2⟩)))).trans
      (Rk.closure_mono (sup_le_sup (iSup₂_le (forall_mem_image2.2 (forall_mem_range.2 fun b f x => ?_))) (base _)))
    exact le_iSup₂_of_le (a b c) (Finset.mem_image.2 ⟨(b, ⟨c, l⟩), Finset.mem_univ _, rfl⟩) (le_iSup₂_of_le f x le_rfl)
  obtain ⟨c, lt, least⟩ := Finset.exists_min_image _ (fun c => ∑ i ∈ .range n, Rk (U i (c + 1)) (U i c)) (Finset.nonempty_range_iff.2 pk)
  replace least := Finset.card_nsmul_le_sum _ _ _ least
  simp only [Finset.sum_comm (s := .range k), Rk.sum_chain' (mono _), Finset.card_range, nsmul_eq_mul] at least
  have steps (i) (l : i < n) : ∃ W' ≥ U i c, S.IsGood (j c) ((S.poly D D : Set S.E) • S.lat (t • X.first)) s ζ (h i) (W i) W' ∧
      Rk (W i) (U i c) ≤ Rk (W i) W' + k * Rk (U i (c + 1)) (U i c) := by
    have o : S.IsIdeal (range (j c)) (U i c) := c.rec (motive := fun b => b ≤ c → S.IsIdeal (range (j c)) (U i b)) (fun _ => ideals ..) (fun b ih lt =>
      .add (toFinite _) (forall_mem_image2.2 (forall_mem_range.2 fun l f m => (lying S.E _).mul_mem ((on ..).2.mono (by
        rintro _ ⟨x, rfl⟩ ⟨y, e⟩; simp [j, copySites] at e; lia)) (odds c i f m))) (ih (by lia))) le_rfl
    have first := le_sup_left.trans (next i l).ge
    have le := below i _ c (anti i.le_succ) fun b _ => iSup₂_le (forall_mem_image2.2 (forall_mem_range.2 fun p f m => by
      rw [map_mul_act, Submodule.map_le_iff_le_comap]; exact ((le_image m).trans first).trans ((off b i).keeps (on ..).1 (on ..).2)))
    have low := (base _).trans (mono i c.zero_le)
    refine J.exists_good free plain pt.le cv (sub c) (poly i l) (lies i) (J.isStep free (sub c) (off c i) (let ⟨_, a, _, _, h, e⟩ := o; e ▸ .of_lies (h · · |>.mono a))
      low le (top i)) low (ideals c i) o
      (le_antisymm ((next i l).trans_le (sup_le_sup_left (mono i c.zero_le) _)) (sup_le first le)) (mono i c.le_succ) pk many.le (mem · · · · |>.2)
      fun p m => ⟨_, sec ⟨p, m⟩, by grw [large, ENNReal.ofReal_add_le, tiny, ofReal_norm], ?_⟩
    rw [← error ⟨p, m⟩, ideal]; simp only [Submodule.map_iSup, ← map_mul_act]
    exact le_sup_of_le_left (iSup₂_le fun f x => le_image (mul_mem_mul (mem_range_self _) x))
  choose! W' ge good le using steps
  refine ⟨j c, n, W, W', h, sub c, ?_, top 0, anti, base n, fun i => ⟨(anti (min_le_right i n)).trans (by simp [eW]), off c i⟩,
    fun i l => ⟨(mono i c.zero_le).trans (ge i l), good i l⟩, ?_⟩
  all_goals have first : S.all ≤ W 0 := eW 0 ▸ (map_one_act _).ge.trans (le_image (.inr (mem_biUnion (by simp) one)))
  · exact first
  have final : Rk (W n) (S.ideal J.N) ≤ .ofReal ε := by simpa [eW, ideal_union]
  have each (i) (m : i ∈ Finset.range n) := (Rk.triangle _ _ (W (i + 1))).trans (add_le_add (le i (by simpa using m)) (Rk.mono_left (mono i (Finset.mem_range_le lt))))
  grw [first, Rk.triangle _ (W n), final, Rk.le_sum_chain, Finset.sum_le_sum each, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, least.trans total, total]
  exact le_of_eq (by ring)

end FormsAsCovers.Summit.Diagonal.Pairing
