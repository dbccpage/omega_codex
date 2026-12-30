import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.Atlas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.MonomialCombinations

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set FormsAsCovers.Powers FormsAsCovers.Summit.Diagonal.True OpHom
open Grand.Variety hiding Term
open Grand.Count (sysMap)
open Submodule (span subset_span span_le)
open scoped Pointwise Grand.Volume

theorem under_middle {k F : Type} [OpField k] [OpField F] [Consts k F] [Serves k F] {A B C D : Set F} (a : A.Finite) (b : B.Finite) (c : C.Finite) (d : D.Finite) :
    Under k 0 (tens (tens A B) (tens C D)) (tens (tens A C) (tens B D)) := let ⟨g, e⟩ := Source.exists_middle
  under_copy (finite_tens (finite_tens a b) (finite_tens c d)).countable g <| forall_tens.2 <| forall_tens.2 fun _ i y j => forall_tens.2 fun z m _ n => by
    simpa only [map_mul, smul_mul', e, mul_assoc, (commute_evenEmbedding_oddEmbedding (od z) (ev y)).left_comm] using mul_mem_tens (mul_mem_tens i m) (mul_mem_tens j n)

section
variable {d : ℕ} (W : Source d) {δ : ℝ}

theorem eventually_terms (q : 0 < δ) {t} (thin : W.Thin (δ / 3) t) {u : W.E → ℕ → Op W.Ω} (mono : ∀ ψ, W.monos.Mono (-ψ) (u ψ)) : ∀ᶠ j in late,
    ∃ M, W.𝓚.smallness.TinySet δ M ∧ Under W.K δ (term W.x '' t) (tens ((fun p : W.Term => W.x p.1 * emb _ W.F (u p.1 j)) '' t) (emb _ W.F '' M)) := by
  have := thin.1.fintype
  choose w mono inv _ using fun ψ => W.monos.inv (mono ψ)
  let v (a : t) := (W.isUnit_units a.1.1).unit
  let b (a : t) (j) := od (ev ((v a)⁻¹.1 j)) * ev (w a.1.1 j)
  obtain ⟨γ, γ0, small⟩ := exists_pos_mul_lt q (Fintype.card t)
  obtain ⟨_, tiny, η, z, clears⟩ := W.exists_clears (δ := δ / 3 / 3) (by positivity) γ0
  obtain ⟨κ, z, brackets⟩ := W.exists_tiny_of_sub z
  have moved {ψ a} (h : W.monos.Mono ψ a) (J) : W.monos.Mono ψ (QuaternionForms.move J <| a ·) := W.monos.copy h _
  have cancel (v : (ℕ → Op W.Ω)ˣ) : (fun j => od (ev (v.1 j))) * (fun j => od (ev (v⁻¹.1 j))) = 1 := funext fun j => by
    simp only [Pi.mul_apply, ← map_mul]; rw [← Pi.mul_apply, Units.mul_inv]; simp
  filter_upwards [thin.2, brackets 1 (by obtain ⟨w, _, -, o, -, h⟩ := W.exists_tiny_mult z; exact h.mono fun i => .subset (o i)) b fun a => by
    have := (W.monos.sub (b := fun j => od (ev ((v a).1 j))) (moved (mono a.1.1) TestsBoundedBy.even)
      (by rw [neg_neg]; exact moved (moved (W.𝓚.mono_units W.𝓢 (.id _) a.1.1) TestsBoundedBy.even) TestsBoundedBy.odd)).unit_mul (cancel (v a))
    rwa [← map_mul, ← map_mul, show _ * (fun j => od (ev ((v a).1 j))) = 1 from cancel (v a)⁻¹, map_one] at this] with j main neg
  obtain ⟨P, neg, h⟩ := clears _ neg
  obtain ⟨i, ⟨g, σ, y, unit, l, h⟩, x₁, x₂⟩ := (h.and (tiny.and (neg (δ / 3 / 3) (by positivity)))).exists
  have tiny := (x₁.tens x₂).copy g
  generalize (g • ·) '' tens _ (P i) = M at h tiny
  let f := emb (Op W.Ω) W.F
  let r (p : W.Term) := ev (W.x p.1 * f (u p.1 j)) * od (f (ev (W.𝓚.units (.id _) p.1 j) * od p.2))
  obtain ⟨Y, dvd, rank⟩ := exists_dvd_all .univ fun a : t => ev (r a) * f y
  refine ⟨_, main.tens tiny, ?_⟩
  rw [image_tens]
  refine (under_move (toFinite _).countable TestsBoundedBy.odd).1.left ((under_move (toFinite _).countable TestsBoundedBy.odd).1.left
    ((under_move (toFinite _).countable TestsBoundedBy.even).1.left (.right ⟨od (f σ), Y, (unit.map f).map od, ?_, ?_⟩ (under_assoc (toFinite _) (toFinite _) (tiny.finite.image _)))))
  · exact rank.trans ((Finset.sum_le_card_nsmul _ _ γ fun _ _ => by grw [rank_mul_le_right, f.rank_map, l]).trans (by simpa using small.le))
  rintro _ ⟨_, ⟨_, ⟨_, ⟨p, k, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨c, sp, near⟩ := mem_sup_ideal.1 (h _ (.inr ⟨⟨p, k⟩, rfl⟩))
  refine ⟨ev (r p) * f c, Submodule.span_mono ?_ (Diagonal.Seeds.mul_mem_span _ (map_mem_span (.id W.K) f.toRingHom.toAddMonoidHom (by simp [f, W.scalars.adjoins.1]) sp)),
    ((dvd ⟨p, k⟩ (by simp)).trans (mul_dvd_mul_left _ (map_dvd f near))).trans (dvd_of_eq ?_)⟩
  · rintro _ ⟨_, ⟨_, ⟨z, m, rfl⟩, rfl⟩, rfl⟩
    exact mem_of_eq_of_mem (congrArg (ev (r p) * ·) (map_oddEmbedding f z)) (mul_mem_tens (mul_mem_tens ⟨p, k, rfl⟩ ⟨_, ⟨p, k, rfl⟩, rfl⟩) (mem_image_of_mem f m))
  have key : ev (u p.1 j) * od (ev (W.𝓚.units (.id _) p.1 j) * od p.2) * b ⟨p, k⟩ j = od (od p.2) := by
    rw [(commute_evenEmbedding_oddEmbedding _ p.2).eq, map_mul od, mul_assoc, mul_assoc, ← mul_assoc (od (ev _)), show od (ev (W.𝓚.units (.id _) p.1 j)) * _ = 1 from congrFun (cancel (v ⟨p, k⟩)) j,
      one_mul, (commute_evenEmbedding_oddEmbedding ..).left_comm, ← map_mul ev, show u p.1 j * _ = 1 from congrFun (inv p.1) j, map_one, mul_one]
  have fix (ψ) : ev (W.x ψ) = W.x ψ ∧ od (W.x ψ) = W.x ψ := ⟨W.scalars.scalar .., W.scalars.scalar ..⟩
  rw [map_sub, mul_sub, sub_left_inj, map_mul f _ (od σ), map_ev f, map_oddEmbedding f, ← mul_assoc, ← map_mul ev, (commute_evenEmbedding_oddEmbedding ..).eq]
  exact congrArg (od (f σ) * ev ·) (show _ = od (od _) by simpa [r, term, fix, mul_assoc] using congr(W.x p.1 * f $key))

variable (o : W.J)

def others : Subring (Op W.Ω) := field (⋃ j ≠ o, range (W.𝓚.op j))

variable {W o}

theorem op_mem_others {j} (h : j ≠ o) (a) : W.𝓚.op j a ∈ others W o := subset_field _ (mem_iUnion₂.2 ⟨j, h, a, rfl⟩)

theorem copy_mem_others (g : Laurent.Sym) {a} : a ∈ others W o → g • a ∈ others W o :=
  copy_mem_field (s := ⋃ j ≠ o, range (W.𝓚.op j)) (fun g _ m => let ⟨j, h, a, e⟩ := mem_iUnion₂.1 m; mem_iUnion₂.2 ⟨j, h, g • a, by rw [map_smul, e]⟩) g

theorem exists_mono_others {ψ : W.E} (z : ψ o = 0) : ∃ a, W.monos.Mono ψ a ∧ ∀ i, a i ∈ others W o := by
  rw [← Finset.univ_sum_single ψ]
  have one : ∃ a, W.monos.Mono 0 a ∧ ∀ i, a i ∈ others W o := ⟨1, W.monos.one, fun _ => one_mem _⟩
  exact Finset.sum_induction (fun j => Pi.single j (ψ j)) (fun ψ => ∃ a, W.monos.Mono ψ a ∧ ∀ i, a i ∈ others W o) (fun _ _ ⟨_, a, h⟩ ⟨_, b, k⟩ => ⟨_, W.monos.mul a b, fun i => mul_mem (h i) (k i)⟩) one
    fun j _ => (eq_or_ne j o).elim (by rintro rfl; rwa [z, Pi.single_zero]) fun h => ⟨_, W.𝓚.mono_op W.𝓢 (j := j) ⟨_, (W.𝓕 j).isUnits.agrees_rep _, rfl⟩, fun _ => op_mem_others h _⟩

variable (W o) in
theorem exists_rows (q : 0 < δ) : ∃ η > 0, ∀ M, W.𝓚.smallness.TinySet η M → ∃ R, Variety.Cover.Tiny (W.𝓕 o).H δ R ∧
    ∃ V ⊆ (others W o : Set _), W.𝓚.smallness.TinySet δ V ∧ Under W.K δ M (tens V (W.𝓚.op o '' R)) := by
  have all (s : Finset W.J) : o ∉ s → ∀ δ > 0, ∃ η > 0, ∀ X : W.J → _, (∀ j, ∃ T, Variety.Cover.Tiny (W.𝓕 j).H η T ∧ Variety.Cover.Row W.k (X j) (W.𝓚.op j '' T)) →
      ∃ V ⊆ (others W o : Set _), W.𝓚.smallness.TinySet δ V ∧ Variety.Cover.Row W.k (∏ j ∈ s, X j) V := by
    induction s using Finset.induction_on with
    | empty => exact fun _ δ z => ⟨1, one_pos, fun _ _ => ⟨1, by simp, let ⟨_, _, _, o, _, h⟩ := W.exists_tiny_mult z; let ⟨i, h⟩ := h.exists
        h.subset (one_subset.2 (Finset.one_subset.1 (o i))), .one⟩⟩
    | insert j s n ih =>
    intro m δ z
    obtain ⟨η, p, ih⟩ := ih (mt Finset.mem_insert_of_mem m) (δ / 3) (by positivity)
    refine ⟨min η (δ / 3 / 2), by positivity, fun X h => ?_⟩
    obtain ⟨⟨T, t, r⟩, V, sub, v, row⟩ := And.intro (h j) (ih X fun j => (h j).imp fun _ => .imp_left (.weaken (min_le_left ..)))
    exact ⟨_, tens_subset.2 (forall_mem_image.2 fun a _ b i => mul_mem (copy_mem_others _ (op_mem_others (by rintro rfl; simp at m) a)) (copy_mem_others _ (sub i))),
      ((W.𝓚.tinySet_op (by positivity) (t.weaken (min_le_right ..))).subset (subset_insert ..)).tens v, Finset.prod_insert (f := X) n ▸ r.tens row⟩
  obtain ⟨γ, z, all⟩ := all (Finset.univ.erase o) (by simp) δ q
  refine (Powers.exists_frac (𝓕 := W.𝓕) (lt_min z q)).imp fun η => .imp_right fun h M t => ?_
  lift M to Finset (Op W.Ω) using t.finite
  obtain ⟨N, small, frac⟩ := h W.𝓚 M t
  have (j : W.J) : ∃ T, Variety.Cover.Tiny (W.𝓕 j).H (min γ δ) T ∧ Variety.Cover.Row W.k (sysMap (W.𝓚.emb j) (N j)) (W.𝓚.op j '' T) :=
    let ⟨A, ⟨_, Q, q, r⟩, o, _⟩ := Powers.Fraction.exists_row (small j).1 ∅
    ⟨A, ⟨_, _, ⟨Q, A, q, r, o, rfl⟩, le_rfl, small j⟩, row_op _ ⟨Q, A, q, r, o, rfl⟩⟩
  obtain ⟨⟨R, tiny, r⟩, V, sub, v, row⟩ := And.intro (this o) (all _ fun j => (this j).imp fun _ => .imp_left (.weaken (min_le_left ..)))
  obtain ⟨Q, A, k, r, one, e⟩ := row.tens r
  rw [Finset.prod_erase_mul _ (fun j => sysMap (W.𝓚.emb j) (N j)) (by simp), ← W.𝓚.prod_apply] at r
  exact ⟨R, tiny.weaken (min_le_right ..), V, sub, v, e ▸ (under_of_frac (frac A ⟨Q, A, k, r, one, rfl⟩)).mono (min_le_right ..)⟩

end

variable {P P' Q : Type} {d d' : ℕ} [FormsAsCovers.Graph.Meets d P] [FormsAsCovers.Graph.Meets d' P'] [Limit.Divisors Q] {W : Counted P} {W' : Counted P'} (o : W'.J) {ε : ℝ}

def other (ψ : W'.E) : ℕ → Op W'.Ω := Classical.epsilon fun a => W'.monos.Mono (-ψ) a ∧ ∀ i, a i ∈ others W'.toSource o

variable {o} in
theorem other_spec {ψ : W'.E} (z : ψ o = 0) : W'.monos.Mono (-ψ) (other o ψ) ∧ ∀ i, other o ψ i ∈ others W'.toSource o :=
  Classical.epsilon_spec (exists_mono_others (ψ := -ψ) (by simpa))

variable (Q) in
theorem eventually_other : ∀ᶠ B in W'.models, ∀ (Y : B.Places Q) (m), ∀ ψ ∈ (B.piece m).V, ψ o = 0 →
    Tendsto (fun i => ({W'.x ψ * emb _ W'.F (other o ψ i)} : Set W'.F)) late (Y.model.systems 0) :=
  (Counted.eventually_models_pairwise_piece fun B => eventually_countable_forall.2 fun ψ : B.V => W'.pieces_narrows (countable_range fun i => {(ψ.1, other o ψ i)})).mono fun B h Y m ψ i z =>
    (((h m _ m.lt_succ_self ⟨ψ, i⟩).tendsto (by rintro _ _ rfl; exact B.mono m.le_succ i) fun _ p => by
      simpa only [neg_neg] using Source.eventually_thin_mono (other_spec z).1 p).congr fun _ => image_singleton (f := term W'.x)).mono_right
        (Model.sections_le_systems (X := Y.model) (n := m + 1) (Q := 0) .zero)

variable (Q) in
theorem eventually_products (f : W.Hom W'.toSource) {proj : W'.E → W.E} (rest : ∀ ψ, (ψ - f.exp (proj ψ)) o = 0)
    (small : ∀ δ > 0, ∀ R, Variety.Cover.Tiny (W'.𝓕 o).H (δ / 2) R → ∃ N, W.𝓚.smallness.TinySet δ N ∧ ofFEmb f.emb '' N = W'.𝓚.op o '' R) :
    ∀ᶠ B in W'.models, ∀ᶠ A in W.models, ∀ (Y : B.Places Q) (S : Set W'.F), (∀ {M N}, M ⊆ S → N ⊆ S → tens M N ⊆ S) →
      (∀ a ∈ others W'.toSource o, emb _ W'.F a ∈ S ∧ ∀ ψ, W'.x (ψ - f.exp (proj ψ)) * emb _ W'.F a ∈ S) → ∀ U ∈ A.model.systems 0, ∀ ε > 0,
        ∀ᶠ V in Y.model.systems 0, ∃ N ∈ U, ∃ M ⊆ S, Y.model.IsSystem ε 0 M ∧ Under W'.K ε V (tens M (f.change.hom '' N)) := by
  obtain ⟨⟨𝒦, sure, known⟩, 𝒦', sure', known'⟩ := And.intro (W.exists_known (P' := P)) (W'.exists_known (P' := Q))
  let χ (ψ) := ψ - f.exp (proj ψ)
  let a (j) (p : W'.Term) := W.ratio j (proj p.1)
  let b (j) (p : W'.Term) := W'.x (χ p.1) * emb _ W'.F (other o (χ p.1) j)
  let good (t : Set W'.Term) (j : ℕ) (δ : ℚ) (R : Set (Op W.Ω) × Set (Op W'.Ω)) := W.𝓚.smallness.TinySet δ R.1 ∧ W'.𝓚.smallness.TinySet δ R.2 ∧ R.2 ⊆ others W'.toSource o ∧
    Under W'.K δ (term W'.x '' t) (tens (tens (b j '' t) (f.change.hom '' (a j '' t))) (tens (emb _ W'.F '' R.2) (f.change.hom '' (emb _ W.F '' R.1))))
  let R (t j δ) := Classical.epsilon (good t j δ)
  have count (B : W'.Piece) := countable_ofPred_finite_subset (Counted.countable_padTerms B)
  filter_upwards [known', eventually_other Q o, Counted.CountableUnitData.eventually ⟨fun B => range fun ψ : B.V => χ ψ, ∅, fun _ => ∅, by simp [countable_range]⟩,
    Counted.eventually_models_pairwise_piece fun B => (eventually_countable_ball (count B)).2 fun t _ => eventually_countable_forall.2 fun x : ℕ × ℚ => sure' (R t x.1 x.2).2] with B known' quot units highIterateCombination_smul
  filter_upwards [known, eventually_countable_forall.2 fun m => eventually_countable_forall.2 fun ψ : (B.piece m).V => W.eventually_mem (proj ψ),
    Counted.eventually_models_pairwise_piece fun _ => eventually_countable_forall.2 fun m => (eventually_countable_ball (count (B.piece m))).2 fun t _ =>
      eventually_countable_forall.2 fun x : ℕ × ℚ => sure (R t x.1 x.2).1] with A known mem later Y S closed base U u ε p
  obtain ⟨θ, z, sub⟩ := (Model.hasBasis_systems 0).mem_iff.1 u
  obtain ⟨⟨x, x0, known⟩, y, y0, known'⟩ := And.intro (known A.places _ (Model.eventually_isSystem _ (half_pos z))) (known' Y _ (Model.eventually_isSystem _ (half_pos p)))
  obtain ⟨δ, q, l⟩ := exists_rat_btwn (lt_min (lt_min x0 y0) (half_pos p))
  simp only [lt_min_iff] at l
  obtain ⟨η, η0, rows⟩ := exists_rows W'.toSource o (half_pos q)
  have pos := lt_min η0 (half_pos q)
  refine (Counted.eventually_thin Y (div_pos pos three_pos)).mono fun V ⟨m, t, terms, thin, under⟩ => ?_
  have := thin.1.to_subtype
  have first : Tendsto (a · '' t) late (A.model.systems 0) := (tendsto_range (X := A.model) (z := fun j (p : t) => a j p) fun p =>
    let ⟨n, i⟩ := (mem m ⟨_, (terms p.2).1⟩).exists
    (((A.piece n).quot (neg_mem i)).mono_right (Model.sections_le_systems (X := A.model) (n := n) (Q := 0) .zero)).congr (by simp [a, Source.ratio])).congr fun _ => (image_eq_range ..).symm
  have second : Tendsto (b · '' t) late (Y.model.systems 0) := (tendsto_range (X := Y.model) (z := fun j (p : t) => b j p) fun p =>
    let ⟨n, i⟩ := units.units m _ ⟨⟨_, (terms p.2).1⟩, rfl⟩; quot Y n _ i (rest _)).congr fun _ => (image_eq_range ..).symm
  obtain ⟨j, ⟨M, tiny, h⟩, first, second⟩ := ((eventually_terms W'.toSource pos thin (u := fun ψ j => ev (other o (χ ψ) j) * od (ofFEmb f.emb (W.𝓚.unit (-proj ψ) j))) fun ψ => by
    convert! W'.monos.mul (W'.monos.copy (other_spec (rest ψ)).1 _) (W'.monos.copy (f.mono (W.𝓚.mono_unit W.𝓢 (-proj ψ))) _) using 1; rw [map_neg]; abel).and
      (((Model.tendsto_systems (X := A.model)).1 first _ (half_pos z)).and ((Model.tendsto_systems (X := Y.model)).1 second _ (half_pos p)))).exists
  obtain ⟨x₁, x₂, low, h⟩ : good t j δ (R t j δ) := Classical.epsilon_spec (p := good t j δ) <| by
    obtain ⟨T, r, V, sub, v, k⟩ := rows M (tiny.mono (min_le_left ..))
    obtain ⟨N, n, e⟩ := small δ q T r
    replace k := k.map (K := W'.K) (emb _ W'.F).toRingHom fun a => ⟨a, (W'.scalars.adjoins.1 a).symm⟩
    rw [← e, coe_toRingHom, image_tens, image_comm (f.change_emb · |>.symm)] at k
    refine ⟨(N, V), n, v.mono (by linarith), sub, (h.trans ((under_of_span (forall_mem_image.2 fun p i => subset_span ?_)).tens k)).mono (by linarith [min_le_right η (δ / 2)])⟩
    refine mem_of_eq_of_mem (s := tens _ _) ?_ (mul_mem_tens ⟨p, i, rfl⟩ ⟨_, ⟨p, i, rfl⟩, rfl⟩)
    have fix (ψ) : ev (W'.x ψ) = W'.x ψ ∧ od (W'.x ψ) = W'.x ψ := ⟨W'.scalars.scalar .., W'.scalars.scalar ..⟩
    simp only [a, b, Source.ratio, map_mul, f.change_x, f.change_emb, fix, map_ev (emb _ W'.F), map_oddEmbedding (emb _ W'.F)]
    rw [(Apart.of_fixed (W'.scalars.scalar · (f.exp _))).commute.symm.mul_mul_mul_comm, ← AddChar.map_add_eq_mul, sub_add_cancel]
  refine ⟨_, sub ((first.tens (known _ 1 (later 0 1 one_pos m t ⟨thin.1, terms⟩ (j, δ)) (x₁.mono l.1.1.le))).mono (add_halves θ).le (add_zero 0).le), _,
    closed (image_subset_iff.2 fun _ _ => (base _ ((other_spec (rest _)).2 j)).2 _) (image_subset_iff.2 fun _ m => (base _ (low m)).1),
    (second.tens (known' _ _ (highIterateCombination_smul m _ m.lt_succ_self t ⟨thin.1, terms⟩ (j, δ)) (x₂.mono l.1.2.le))).mono (add_halves ε).le (add_zero 0).le, ?_⟩
  rw [image_tens]
  exact ((under.trans h).right (under_middle second.1 (first.1.image _) (x₂.finite.image _) ((x₁.finite.image _).image _))).mono (by linarith [min_le_right η (δ / 2)])

end FormsAsCovers.Summit.Far.Halves
