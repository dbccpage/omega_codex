import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.ShallowHalf
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.SheetData

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Middle.Input

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Blur.ModuleRanks Topology Submodule FormsAsCovers.Summit.Robustness.Bridge
open scoped ENNReal NNReal Grand.Volume

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} {P α : Type} [Divisors P] {d N K : ℕ}
  {X : Summit.Model P d} [Variety.Consts (Legs c) X.self.Fn] {far : Bool} {E : Scene c X N far} {T ω : ℚ} {m : ℝ≥0} (D : Input E T m)

set_option maxHeartbeats 800000

abbrev sent (ω : ℚ) (K k : ℕ) (b : ∀ q, (E.L q).G) (s : ℚ) (q) := ⨆ x ∈ (E.L q).𝒜 ((K + 1) • (E.L q).h - b q),
  ((D.plain ω q).row (E.ψ q (k • (E.L q).h) - (s : ℝ) • E.ω q)).map ((D.times q).act TestsBoundedBy.odd ((E.ρ q).val x))

def Absorbs (ω : ℚ) (K k : ℕ) (b : ∀ q, (E.L q).G) : Prop := ∀ s, E.T.len (D.sent ω K k b s) (D.prod (D.nil ω (E.index (K + 1))) ((K + 1 : ℕ) - s)) = 0

def Sends (𝒯 : ∀ q : E.I × ℕ, Set (E.S q.1).Φ) (U W : ∀ q, Submodule (E.R q) (D.V q)) : Prop :=
  ulim E.T.𝒰 (fun q => E.T.ℓ q (span _ {v | ∃ φ ∈ 𝒯 q, Lies (placed ∅)ᶜ φ ∧ ∃ ξ ∈ U q, φ • ξ = v}) (W q)) = 0

theorem absorbs [Fintype α] {k : ℕ} {b : ∀ q, (E.L q).G} (row : α → E.β) {𝒯 : Option α → ∀ q : E.I × ℕ, Set (E.S q.1).Φ}
    (empty : ∀ a ∉ Set.range row, ∀ s : ℚ, ∀ᶠ q in E.T.𝒰, X.self.secs ((E.ρ q).deg (E.ψ q (k • (E.L q).h) - (s : ℝ) • E.ω q - E.base a q)) = ⊥)
    (bounds : ∀ s : ℚ, letI t : ℚ := (K + 1 : ℕ) - s; Far.Halves.Bounds E.F E.T.𝒰 𝒯 (fun a q => (E.ρ q).deg (a.elim ((t : ℝ) • E.ω q) fun a =>
      (K + 1) • (E.L q).h - b q + (E.ψ q (k • (E.L q).h) - (s : ℝ) • E.ω q - E.base (row a) q))) (max (t : ℝ) 0 ^ (2 * frank n - 2)))
    (near : ∀ a, D.Sends (𝒯 a) (a.elim (D.nil ω (E.index (K + 1))) (D.row ω <| row ·)) (D.nil ω (E.index (K + 1)))) : D.Absorbs ω K k b := fun s => by
  have steady := ((D.nil_based ω (E.index (K + 1))).mono (V' := placed ∅) bot_le).isSteady E.F E.slopes
    (ne_top_of_le_ne_top ((D.lattices _).finite ω) (ultralimit_mono₂ fun q => (E.T.ℓ q).mono_left (D.nil_le ω _ q)))
    (fun i => ne_top_of_le_ne_top (D.each ω _ i) (ultralimit_mono₂ fun _ => (E.T.ℓ _).mono_left (D.nil_le ω _ _))) D.times
    (fun q ψ => ⟨⟨⟨fun a : _ →+ D.V q => a ψ, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩) fun _ _ _ => rfl
  have same := steady.same E.free E.nested (t := (K + 1 : ℕ) - s) (fun p q => le_iSup_of_le none ((D.times q).prod_mono
      ((smul_le_smul_of_nonneg_left (E.le q) (Rat.cast_pos.2 p).le).trans (E.smul q _).ge)))
    ((bounds s E.T D.times rfl (fun _ _ _ => rfl) near steady.finite).trans_eq (by rw [ENNReal.ofReal_one, one_mul, mul_comm (E.T.len _ _)]))
  have null := (E.T.len_lim ..).symm.trans same.2
  refine bot_unique (null.le.trans' (ultralimit_mono ((Filter.eventually_all.2 fun a => Filter.eventually_imp_distrib_left.2 (empty a · s)).mono fun q empty => (E.T.ℓ q).mono_left
    (iSup₂_le fun x m => map_le_iff_le_comap.2 (iSup_le fun a => ?_)))))
  obtain ⟨a, rfl⟩ | no := em (a ∈ Set.range row)
  · exact ((D.times q).maps (Summit.Model.Over.move_mem_sections_of_mem TestsBoundedBy.odd ((E.ρ q).mem m)) ((OpField.lies _).mono (by simp))).trans
      (comap_mono (le_iSup_of_le (some a) ((D.times q).prod_mono (map_add ..).ge)))
  refine span_le.2 ?_
  rintro _ ⟨z, m, -, u, -, ξ, -, rfl⟩
  simp [show z = 0 from (empty a no).le m]

variable {D} in
theorem Sheet.IsBuilt.moved {S : D.Sheet} (built : S.IsBuilt) {M} [Fintype (Formal.gen M)] (good : E.terms.Good M.gen) (lt : K < N) [Finite α] {k : α → ℕ} {b : α → _}
    (h : ∀ i, D.Absorbs S.ω K (k i) (b i)) :
    gap E.T.𝒰 (fun q => (((S.wide M q).along ((S.reading.regrades q).onColumns _)).moved (.range fun i => (k i • (E.L q).h, b i q))).row ((K + 1) • (E.L q).h))
      ((S.reading.bot M).nth (K + 1)) = 0 := by
  have := Fintype.ofFinite α
  let U (o : M.Ω) (p : α × M.gen × Fin S.k) (q) := (D.sent S.ω K (k p.1) (b p.1) (M.e + p.2.1.1.deg) q).map ((S.carrier q).fix (p.2.1.1.q o p.2.2))
  let W (q) := (S.carrier q).nil.row (degree E.ω E.base ((K + 1 : ℕ) - M.e) (E.index (K + 1)) q)
  have null (o p) : E.T.len (U o p) W = 0 := by
    obtain ⟨B⟩ := built
    have last := (E.T.len_lim ..).symm.trans (B.rows.nil E.free E.nested (fun _ => rfl) (V := sharedSites) ((good.2 _ p.2.1.2).2 o p.2.2) ((K + 1 : ℕ) - M.e) (E.index (K + 1)))
    rw [sub_sub] at last
    have nil := (E.T.len_lim ..).symm.trans (B.rows.same_nil E.free E.nested (fun _ => rfl) (V := sharedSites) ((K + 1 : ℕ) - (M.e + p.2.1.1.deg)) (E.index (K + 1))).1
    rw [(B.eq (E.index (K + 1))).2.1] at nil
    exact null_le (null_le (h p.1 (M.e + p.2.1.1.deg)) nil
      fun q => (E.T.ℓ q).triangle ..) last fun q => ((E.T.ℓ q).triangle ..).trans (add_le_add ((E.T.ℓ q).map_le ..) le_rfl)
  let A (q) := (((S.wide M q).along ((S.reading.regrades q).onColumns _)).moved (.range fun i => (k i • (E.L q).h, b i q))).row ((K + 1) • (E.L q).h)
  have top (q) : A q ≤ pi .univ fun o => ⨆ p, U o p q := iSup₂_le <| by
    rintro _ ⟨i, rfl⟩
    refine iSup₂_le fun z m => ?_
    rintro _ ⟨_, ⟨ξ, mem, rfl⟩, rfl⟩ o -
    refine Set.mem_of_eq_of_mem ((congrFun ((S.carrier q).isMap_mat (S.entries M) z ξ) o).symm.trans (Carrier.mat_apply ..)) (Submodule.sum_mem _ fun p _ =>
      mem_iSup_of_mem (i, p) (mem_map_of_mem (mem_iSup_of_mem z (mem_iSup_of_mem m (mem_map_of_mem (S.free_le M q _ mem p trivial))))))
  have bot (q) : pi .univ (fun _ : M.Ω => W q) ≤ ((S.carrier q).bot (E.ω q) M).row (E.ψ q ((K + 1) • (E.L q).h)) := by
    rw [E.eq _ (Finset.mem_Icc.2 ⟨K.succ_pos, lt⟩) q]
    exact le_sup_of_le_right (pi_mono fun _ _ => (congrArg (S.carrier q).nil.row (AreRows.degree_sub _ M.e _ q)).ge)
  have key : E.T.len A (fun q => ((S.carrier q).bot (E.ω q) M).row (E.ψ q ((K + 1) • (E.L q).h))) = 0 :=
    bot_unique ((ultralimit_mono₂ fun q => ((E.T.ℓ q).mono (top q) (bot q)).trans (((E.T.ℓ q).pi ..).trans_le (Finset.sum_le_sum fun _ _ => (E.T.ℓ q).iSup_le_sum ..))).trans
      ((ultralimit_sum ..).trans (Finset.sum_eq_zero fun o _ => (ultralimit_sum ..).trans (Finset.sum_eq_zero fun p _ => null o p))).le)
  rw [← E.T.len_lim, ← gap_eq E.gauge] at key
  exact key

end FormsAsCovers.Summit.Robustness.Middle.Input

namespace FormsAsCovers.Summit.Robustness.Whole

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Finset
open Grand.Variety (od emb)
open scoped Grand.Volume ENNReal

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} {P α : Type} [Divisors P] {d N K : ℕ}
  {X : Summit.Model P d} [Variety.Consts (Middle.Legs c) X.self.Fn] {far : Bool} {E : Middle.Scene c X N far} {T : ℚ} {m : NNReal} {D : Middle.Input E T m}

set_option maxHeartbeats 800000 in
theorem exists_frame_of_absorbs [Finite α] {S : D.Sheet} {M} (built : S.IsBuilt) (good : E.terms.Good (Formal.gen M)) (src : ∀ x ∈ M.gen, x.src = none) (lt : K < N) {k : α → ℕ} {b : α → _}
    (clears : ∀ i, D.Absorbs S.ω K (k i) (b i)) :
    ∃ F : Frame E.T.𝒰 N (K + 1) (fun q => {x | (E.ρ q).val x = 1}) (fun q => .range fun i => (k i • (E.L q).h, b i q)) (read S M),
      ∀ q, Nonempty (Blocks (E.S q.1) (E.F q.1).gens (E.ρ q).val (parts D S.ω q) (F.lattice q)) := by
  have := good.1.fintype
  have one (q J x) (e : (E.ρ q).val x = 1) : onColumns J (S.carrier q).fn x = 1 := (congrArg (onColumns J ((D.times q).act TestsBoundedBy.odd)) e).trans (map_one _)
  refine ⟨⟨S.reading.top M, S.reading.bot M, fun q => (S.free M q).along ((S.reading.regrades q).onColumns _), fun q => (S.carrier q).isMap_mat (S.entries M), rfl,
    fun q _ => S.top_le M q _, fun q _ => S.finite_free M q _, fun q x e => ⟨one q _ x e, one q _ x e⟩, fun n m => ?_, ?_, built.moved good lt clears⟩,
    fun q => ⟨(D.times q).x, fun s u ξ => (E.F q.1).eq s u ▸ (D.times q).x_mul s u ξ, ((D.times q).pi (M.gen × Fin S.k)).mul, fun _ _ _ => rfl, Prod.snd, fun p x => x.1 = p.1,
      fun a p => (E.ρ q).deg (E.ψ q a - (S.shift M q p.1 + E.base p.2 q)), (S.free M q).along ((S.reading.regrades q).onColumns _), fun _ => S.finite_free M q _,
        fun _ => iSup_congr fun _ => ?_, fun _ => rfl, rfl⟩⟩
  · exact .trans (congrArg₂ (gap _) (funext fun q => congrArg (S.wide M q).row (E.eq n m q)) (funext fun q => congrArg ((S.carrier q).top (E.ω q) M).row (E.eq n m q))) (built.near src _ _)
  · rw [Robustness.Bridge.gap_eq E.gauge]
    exact ((E.T.len_lim ..).trans (congrArg (E.T.len · _) (funext fun q => congrArg (S.free M q).row (E.eq N (mem_Icc.2 (by omega)) q)))).trans_ne (S.bounded_free M _ _)
  simp only [← (E.F q.1).eq, Set.image_empty]; rfl

end FormsAsCovers.Summit.Robustness.Whole
