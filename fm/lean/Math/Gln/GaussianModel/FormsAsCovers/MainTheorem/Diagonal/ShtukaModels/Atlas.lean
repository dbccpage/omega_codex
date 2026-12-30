import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.BaseChart
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Sections

noncomputable section

namespace FormsAsCovers.Summit

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set FormsAsCovers.Powers FormsAsCovers.Summit.Diagonal.True OpHom
open Grand.Variety hiding Term
open Grand.Limit (IsConvex)
open Submodule (span subset_span span_le)
open scoped Pointwise Grand.Volume

variable {P P' : Type} {d : ℕ} [FormsAsCovers.Graph.Meets d P] [Limit.Divisors P'] {W : Counted P} {ε δ : ℝ}

theorem Model.IsSystem.cancel {X : Model P' d} {N : Set X.F} {σ} (f : N.Finite) (u : IsUnit σ) (z : 0 ≤ ε) : X.IsSystem ε 0 (tens (insert 1 N) {σ}) → X.IsSystem (ε + ε) 0 N := by
  rintro ⟨-, τ, -, y, big, small, h⟩
  obtain ⟨g, assoc⟩ := exists_assoc
  replace h (a) (m : a ∈ insert 1 N) := Over.IsCleared.copy_mem g (h _ ⟨_, mul_mem_tens m rfl, rfl⟩)
  have mv (s) : X.self.embed (ev s) = ev (X.self.embed s) ∧ X.self.embed (od s) = od (X.self.embed s) := ⟨hom_move .., hom_move ..⟩
  simp only [map_mul, mv, smul_mul', assoc] at h
  simp only [mul_assoc, ← map_mul od] at h
  obtain ⟨γ, e : od _ = _⟩ := QuaternionForms.exists_move_eq TestsBoundedBy.odd (ev (X.self.embed σ) * od τ)
  obtain ⟨β, m, c, eq⟩ := mem_sup_ideal.1 (Over.IsCleared.copy_mem γ⁻¹ (h 1 (.inl rfl)))
  rw [map_one, map_one, one_mul, e, inv_smul_smul] at eq
  obtain ⟨w, a, b, l⟩ := exists_gcd (g • y) (od (γ⁻¹ • g • y))
  have le : ε • X.first ≤ (ε + ε) • X.first := smul_le_smul_of_nonneg_right (by linarith) X.first_nonneg
  refine ⟨f, Over.IsCleared.weaken le_rfl le (add_le_add le_rfl le) ⟨β, by simpa using m, w, ?_, by simp only [norm_hom, rank_smul] at l; linarith,
    forall_mem_image.2 fun s i => ?_⟩⟩
  · have := (norm_sub_norm_le ..).trans (eq ▸ rank_mul_le_left (γ⁻¹ • g • y) c)
    rw [rank_unit_mul ((u.map _).map _), norm_hom, rank_smul, rank_smul] at this; linarith
  refine mem_sup_ideal.2 ((mem_sup_ideal.1 (h s (.inr i))).imp fun t => .imp_right fun k => ?_)
  convert ((Dvd.intro _ a).trans k).sub ((Dvd.intro _ b).mul_right (od c * ev (X.self.embed s))) using 1
  rw [← mul_assoc (od _), ← map_mul od, ← eq, ← (commute_evenEmbedding_oddEmbedding ..).eq, map_sub]; noncomm_ring

namespace Counted

structure Atlas.Places (A : W.Atlas) (P' : Type) [Limit.Divisors P'] where
  val : P' → Val W.E
  unit (ψ) : (val · ψ) ∈ Limit.units P'
  weak : P' → ℝ
  le_weak (p) : Limit.majorant p ≤ weak p
  dense {D : P' → ℝ} : IsConvex D → ∀ ε > 0, ∃ n Q, IsPolytope Q ∧ ∀ p, |Q ((val p).comp (A.piece n).V.subtype.toAddMonoidHom) - D p| ≤ ε * weak p
  vol : (P' → ℝ) → ℝ
  vol_eq {n Q} : IsPolytope Q → (A.piece n).chart.variety.vol Q = vol fun p => Q ((val p).comp (A.piece n).V.subtype.toAddMonoidHom)
  vol_near {u} : IsConvex u → ∀ ε > 0, ∃ δ > 0, ∀ v, IsConvex v → (∀ p, |v p - u p| ≤ δ * weak p) → |vol v - vol u| ≤ ε

abbrev Atlas.Places.model {A : W.Atlas} (Y : A.Places P') : Model P' (d + 1) := { Y with
  k := W.K
  F := W.F
  E n := (A.piece n).V
  chart n := (A.piece n).chart
  val n p := (Y.val p).comp (A.piece n).V.subtype.toAddMonoidHom
  unit _ _ := Y.unit _
  mono l := ⟨(Submodule.inclusion (A.mono l)).toAddMonoidHom, ⟨fun _ => (Source.Piece.x ..).trans (Eq.symm (Source.Piece.x ..)), by simpa using A.base l⟩, fun _ => rfl⟩ }

abbrev Atlas.places (A : W.Atlas) : A.Places P := { A.model with val := W.val, unit ψ := (W.mem_units _).2 ⟨ψ, rfl⟩ }

example (A : W.Atlas) : A.places.model = A.model := rfl

theorem eventually_models_pairwise_piece {p : W.Piece → W.Piece → Prop} (h : ∀ B, ∀ᶠ C in W.pieces, p B C) : ∀ᶠ A in W.models, ∀ m, ∀ n > m, p (A.piece m) (A.piece n) := by
  choose S c h using h
  exact (CountableUnitData.eventually ⟨fun _ => ∅, ∅, S, by simpa⟩).mono fun A o m n l => h _ _ (o.later l)

variable (W) in
theorem exists_known : ∃ 𝒦 : Set (Op W.Ω) → W.Piece → Prop, (∀ N, ∀ᶠ B in W.pieces, 𝒦 N B) ∧ ∀ᶠ A in W.models, ∀ (Y : A.Places P'), ∀ V ∈ Y.model.systems 0, ∃ δ > 0,
    ∀ N n, 𝒦 N (A.piece n) → W.𝓚.smallness.TinySet δ N → emb _ W.F '' N ∈ V := by
  choose w tiny η pos h using fun m : ℕ => W.exists_clears (Nat.one_div_pos_of_nat (n := m)) (Nat.one_div_pos_of_nat (n := m))
  refine ⟨fun N B => ∀ m, W.𝓚.smallness.TinySet (η m) N → ∃ P : ℕ → Set (Op W.Ω), Tendsto (emb _ W.F '' P ·) late (B.chart.variety.sections 0) ∧
    ∀ᶠ i in late, ∃ g : Laurent.Sym, W.Clears (1 / (m + 1)) N ((g • ·) '' tens (w m i) (P i)), fun N => eventually_countable_forall.2 fun m =>
      eventually_imp_distrib_left.2 fun t => let ⟨P, neg, h⟩ := h m N t; (W.pieces_narrows (countable_range fun i => (0, ·) '' P i)).mono fun B n =>
        ⟨P, by simpa using n.tendsto (by simp) fun δ q => (neg δ q).mono fun _ => Source.thinFor_zero, h⟩,
    (eventually_narrows W (countable_range fun p => (0, ·) '' w.uncurry p)).mono fun A narrows Y V v => ?_⟩
  obtain ⟨ε, q, sub⟩ := (Model.hasBasis_systems 0).mem_iff.1 v
  have q : 0 < ε / 6 := by positivity
  have sec (n) := Model.sections_le_systems (X := Y.model) (n := n) (Q := 0) .zero (Model.eventually_isSystem _ q)
  obtain ⟨δ, z, narrow⟩ := (narrows 0).sections (sec 0)
  obtain ⟨m, l⟩ := exists_nat_one_div_lt (lt_min z q)
  rw [lt_min_iff] at l
  refine ⟨_, pos m, fun N n known t => ?_⟩
  obtain ⟨P, lim, h⟩ := known m t
  obtain ⟨i, ⟨g, σ, y, u, small, h⟩, a, b⟩ := (h.and ((tiny m).and (lim (sec n)))).exists
  replace a := Source.term_zero (w m i) ▸ narrow _ ⟨(m, i), rfl⟩ (by simp) (Source.thinFor_zero (a.mono l.1.le))
  refine sub ((Model.IsSystem.cancel (t.finite.image _) (u.map (emb _ W.F)) (by positivity) ((((Model.IsSystem.tens a b).copy g).move TestsBoundedBy.odd).mono le_rfl (add_zero 0).le |>.congr
    (finite_tens ((t.finite.image _).insert _) (finite_singleton _)) (((emb _ W.F).rank_map y).trans_le (small.trans l.2.le)) ?_)).mono (by linarith))
  rw [← map_one (emb (Op W.Ω) W.F), ← image_insert_eq]
  refine tens_subset.2 (forall_mem_image.2 fun s k _ (e : _ = _) => ?_)
  obtain ⟨c, k, dvd⟩ := mem_sup_ideal.1 (h s k)
  refine mem_sup_ideal.2 ⟨emb _ W.F c, ?_, by simpa [e] using map_dvd (emb _ W.F) dvd⟩
  simpa [← image_tens, image_image] using! map_mem_span (.id W.K) (emb (Op W.Ω) W.F).toRingHom.toAddMonoidHom (by simp [W.scalars.adjoins.1]) k

variable {A : W.Atlas} (Y : A.Places P')

def padTerms (B : W.Piece) : Set W.Term := (B.V : Set W.E) ×ˢ ⋃ i, Prod.snd '' (B.exists_terms.choose i : Set (B.V × Op W.Ω))

instance (B : W.Piece) : Countable B.V := have := B.chart.finite; Finsupp.Countable.of_moduleFinite (R := ℚ)

theorem countable_padTerms (B : W.Piece) : (padTerms B).Countable := .prod (inferInstanceAs (Countable B.V)) (countable_iUnion fun _ => (toFinite _).countable)

theorem eventually_thin (q : 0 < δ) : ∀ᶠ N in Y.model.systems 0, ∃ n, ∃ t ⊆ padTerms (A.piece n), W.Thin δ t ∧ Under W.K δ N (term W.x '' t) := by
  classical
  have := (A.piece 0).chart.finite
  obtain ⟨r, r0, η, z, shift⟩ := W.exists_thin_shift _ (A.piece 0).chart.polytope (A.piece 0).chart.variety.H_nonneg q
  obtain ⟨w, w0, l⟩ := exists_pos_rat_lt r0
  let j (n) := Submodule.inclusion (A.mono (Nat.zero_le n))
  have near {w : ℚ} (z : 0 ≤ w) : Y.model.Near ((w : ℝ) • Y.model.first) fun n G => w * (A.piece 0).chart.H (G.comp (j n).toAddMonoidHom) :=
    ⟨Y.model.isConvex (n := 0) ((A.piece 0).chart.polytope.ratCast_smul z), fun n => ((A.piece 0).chart.polytope.ratCast_smul z).comp _, fun ε q => .of_forall fun n p =>
      (abs_eq_zero.2 (sub_self _)).trans_le (mul_pos q (Y.model.weak_pos p)).le⟩
  have frac := Model.systems_frac (near le_rfl) (near w0.le) (Y.model.isBig_first.smul (mod_cast w0)).3 q
  rw [Rat.cast_zero, zero_smul] at frac
  filter_upwards [frac, Model.systems_finite 0] with N h fin
  obtain ⟨n, h⟩ := (Variety.eventually_pair_iff_eventually_eventually.1 h).exists
  obtain ⟨i, ⟨u, y, γ, unit, small, h⟩, thin, base⟩ := (h.and ((A.piece n).exists_terms.choose_spec η z)).exists
  have Ψ := ((A.piece n).chart.finite_grid i fun G => w * (A.piece 0).chart.H (G.comp (j n).toAddMonoidHom)).preimage (Submodule.inclusion_injective (A.mono n.zero_le)).injOn
  refine ⟨n, _, ?_, shift Ψ.toFinset (fun ψ m G => ?_) thin, (under_copy fin.countable γ fun _ => mem_image_of_mem _).left ⟨u, y, unit, small, forall_mem_image.2 fun a m =>
    (mem_sup_ideal.1 (h a m)).imp fun _ => .imp_left (Submodule.span_mono ?_ ·)⟩⟩
  · rintro _ ⟨ψ, -, _, ⟨p, m, rfl⟩, rfl⟩; exact ⟨(j n ψ + p.1).2, mem_iUnion.2 ⟨i, p, m, rfl⟩⟩
  · obtain ⟨g, e⟩ := (j n).exists_leftInverse_of_injective (Submodule.ker_inclusion ..)
    have le := (Ψ.mem_toFinset.1 m).2 (G.comp g.toAddMonoidHom)
    have eq : (G.comp g.toAddMonoidHom).comp (j n).toAddMonoidHom = G := AddMonoidHom.ext fun x => congr(G ($e x))
    rw [eq] at le
    exact (congr($eq ψ).ge.trans le).trans (mul_le_mul_of_nonneg_right l.le ((A.piece 0).chart.variety.H_nonneg G))
  rintro _ ⟨_, ⟨ψ, m, rfl⟩, b, k, rfl⟩
  simp only [Pi.add_apply, zero_mul, zero_add] at m
  obtain ⟨ψ, rfl⟩ : ψ ∈ (j n).range := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).1 fun g o =>
    have le {g} (o : g ∈ (j n).range.dualAnnihilator) : g ψ ≤ 0 := Rat.cast_nonpos.1 ((m.2 ((Rat.castHom ℝ).toAddMonoidHom.comp g.toAddMonoidHom)).trans_eq
      (mul_eq_zero_of_right _ (.trans (congrArg _ (AddMonoidHom.ext (g := 0) fun x => Rat.cast_eq_zero.2 ((Submodule.mem_dualAnnihilator _).1 o _ ⟨x, rfl⟩)))
        (by obtain ⟨_, _, e⟩ := (A.piece 0).chart.polytope; simp [e]))))
    (le o).antisymm (by simpa using le (neg_mem o))
  obtain ⟨p, o, rfl⟩ := base b k
  exact ⟨_, mem_image2_of_mem (Ψ.mem_toFinset.2 m) ⟨p, o, rfl⟩, by simp [term, (A.piece n).x, AddChar.map_add_eq_mul, mul_assoc, j]⟩

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {ι : Type} [Fintype ι] (H : W.Fibres 𝓖 ι)

local notation "𝔽" => Op (Sht (matrices L) n)

theorem exists_rays : ∃ 𝒩 : Set 𝔽 → W.Piece → Prop, (∀ N, ∀ᶠ B in W.pieces, 𝒩 N B) ∧ ∀ᶠ A in W.models, ∀ (Y : A.Places P') (i), ∀ η > 0, ∀ V ∈ Y.model.systems 0,
    ∃ C > 0, ∃ γ > 0, ∀ N m, 𝒩 N (A.piece m) → Variety.Cover.Tiny 𝓖.factor.H γ N → ∃ R μ, H.f i '' R ∈ V ∧ IsRay 𝓖 η C μ N R := by
  obtain ⟨𝒦, sure, known⟩ := W.exists_known (P' := P')
  choose C C0 γ pos h using fun m : ℕ => exists_isRay 𝓖 (Nat.one_div_pos_of_nat (n := m)) (half_pos (Nat.one_div_pos_of_nat (n := m)))
  refine ⟨fun N B => ∀ m, Variety.Cover.Tiny 𝓖.factor.H (γ m) N → ∃ R μ, (Variety.Cover.Tiny 𝓖.factor.H (1 / (m + 1) / 2) R ∧ IsRay 𝓖 (1 / (m + 1)) (C m) μ N R) ∧
    ∀ i, 𝒦 (ofFEmb (H.emb i) '' R) B, fun N => eventually_countable_forall.2 fun m => eventually_imp_distrib_left.2 fun t => let ⟨R, μ, h⟩ := h m N t
      (eventually_all.2 fun i => sure (ofFEmb (H.emb i) '' R)).mono fun _ k => ⟨R, μ, h, k⟩, known.mono fun A known Y i η q V v => ?_⟩
  obtain ⟨δ, z, known⟩ := known Y V v
  obtain ⟨m, l⟩ := exists_nat_one_div_lt (lt_min z q)
  rw [lt_min_iff] at l
  refine ⟨_, C0 m, _, pos m, fun N j k t => ?_⟩
  obtain ⟨R, μ, ⟨tiny, r⟩, k⟩ := k m t
  exact ⟨R, μ, mem_of_eq_of_mem (image_comp (emb _ W.F) (ofFEmb (H.emb i)) R) (known _ j (k i) ((H.tiny (by positivity) i R tiny).mono l.1.le)),
    r.tiny.mono l.2.le, r.large, by linarith [r.many], r.few.weaken l.2.le le_rfl, r.absorbs.trans l.2.le⟩

variable (C : H.base.Small)

theorem eventually_near {D} (c : IsConvex D) (q : 0 < δ) {s : Set W.F} (base : range (emb (C.Field H.hom) W.F) ⊆ field s) (copy : ∀ g : Laurent.Sym, ∀ a ∈ s, g • a ∈ s)
    (scalar : ∀ m, ∀ ψ ∈ (A.piece m).V, W.x ψ ∈ field s) (factor : ∀ i a, H.f i a ∈ field s) : ∀ᶠ N in Y.model.systems D, Under W.K δ N (field s) := by
  obtain ⟨⟨Q, a⟩, T, b⟩ := And.intro (Y.model.exists_near c) (Y.model.exists_near Y.model.isConvex_first)
  obtain ⟨η, z, rows⟩ := H.exists_rows (C.consts_subset H.hom) (fun a => ⟨_, C.emb_compatibility _ a⟩) (half_pos q)
  filter_upwards [Model.systems_frac a b Y.model.vol_first (half_pos q), Model.systems_finite D] with N h fin
  obtain ⟨m, h⟩ := (Variety.eventually_pair_iff_eventually_eventually.1 h).exists
  obtain ⟨i, ⟨u, y, γ, unit, small, h⟩, thin, terms⟩ := (h.and ((A.piece m).exists_terms.choose_spec η z)).exists
  obtain ⟨j, tiny⟩ := thin.2.exists
  obtain ⟨R, -, e, w, o, l, rows⟩ := rows _ tiny
  refine add_halves δ ▸ ((under_copy fin.countable γ fun _ => mem_image_of_mem _).left ⟨u, y, unit, small, forall_mem_image.2 fun a m => mem_sup_ideal.1 (h a m)⟩).trans
    ((under_move (k := W.K) (F := W.F) ((A.piece m).chart.variety.finite_pad _ i).countable TestsBoundedBy.odd).1.left ⟨e, w, o, l, ?_⟩)
  rintro _ ⟨_, ⟨_, ⟨ψ, -, rfl⟩, b, k, rfl⟩, rfl⟩
  obtain ⟨p, mem, rfl⟩ := terms b k
  obtain ⟨r, sp, dvd⟩ := rows _ ⟨_, ⟨_, ⟨p, mem, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨v, eq⟩ := (((Pi.isUnit_iff.1 (W.isUnit_units p.1) j).map (emb _ W.F)).map ev)
  have word (φ) : emb _ W.F (W.𝓚.unit φ j) ∈ field s := by
    simp only [Compositum.unit, Compositum.word, Pi.list_prod_apply, map_list_prod, List.map_map]
    refine list_prod_mem (List.forall_mem_map.2 fun t _ => ?_)
    obtain ⟨i, rfl⟩ | o := em (t ∈ range H.index)
    · exact ((H.eq i).symm.subst (motive := fun x : Σ 𝓕 : Factor, SitedFieldEmbedding 𝓕.F W.Ω => ∀ a, emb _ W.F (ofFEmb x.2 a) ∈ field s) (factor i)) _
    obtain ⟨a, e⟩ := range_mono (H.lower t o) ⟨Volume.ofMap ((W.𝓕 t).u (φ t) j).rep.1, rfl⟩
    exact base ⟨_, (C.emb_compatibility _ a).trans (congrArg _ e)⟩
  have all (l) : tensAll (fun i => H.f i '' R i) l ⊆ field s := l.rec (by simp [tensAll]) fun i _ h =>
    tens_subset.2 fun _ m => forall_mem_image.2 fun a _ => mul_mem (copy_mem_field copy _ (h m)) (copy_mem_field copy _ (factor i a))
  refine ⟨r * (↑v⁻¹ * W.x (ψ + p.1)), subset_span (mul_mem (Submodule.span_induction (all _) (zero_mem _) (fun _ _ _ _ => add_mem) (fun _ _ _ x => mul_mem x (base ⟨_, rfl⟩)) sp)
    (mul_mem ((isSub_field s).2 (eq ▸ copy_mem_field copy _ (by by_cases e : p.1.1 = 0 <;> simp [Compositum.units, e, word]))) (scalar m _ (ψ + p.1).2))),
      (dvd.mul_right (↑v⁻¹ * W.x (ψ + p.1))).trans (dvd_of_eq ?_)⟩
  have fix (ψ) : od (W.x ψ) = W.x ψ := W.scalars.scalar ..
  rw [sub_mul, sub_left_inj, mul_assoc, show emb _ W.F _ = od (emb _ W.F p.2) * v by simp [eq, (commute_evenEmbedding_oddEmbedding ..).eq], mul_assoc, v.mul_inv_cancel_left,
    ← (Apart.of_fixed (W.scalars.scalar · _)).commute.eq]
  show _ = e * od _
  simp [term, (A.piece m).x, AddChar.map_add_eq_mul, mul_assoc, fix]

def lower : Submodule ℚ W.E := C.V.map H.hom.exp.toRatLinearMap

theorem eventually_boxes {𝒩 : Set 𝔽 → W.Piece → Prop} (sure : ∀ N, ∀ᶠ B in W.pieces, 𝒩 N B) : ∀ᶠ A in W.models, ∀ Y : A.Places P', ∀ ε > 0, ∀ V ∈ Y.model.systems 0,
    ∀ᶠ N in Y.model.systems 0, ∃ (m j : ℕ) (S : Finset W.E), (S.Nonempty ∧ ↑S ⊆ ((A.piece m).V : Set W.E) ∧ InjOn (lower H C).mkQ S) ∧ W.ratio j '' S ∈ V ∧
      ∃ (Q : Finset W.F) (T : ι → Set 𝔽), Q.card ≤ 2 * S.card ∧ (∀ i, Variety.Cover.Tiny 𝓖.factor.H ε (T i) ∧ 𝒩 (T i) (A.piece (m + 1))) ∧
        Under (C.Field H.hom) ε (tens N (W.ratio j '' S)) (tens Q (tensAll (fun i => H.f i '' T i) Finset.univ.toList)) := by
  have const := C.consts_subset H.hom
  let good (t : Set W.Term) (S : Set W.E) (j k : ℕ) (T : ι → Set 𝔽) := (∀ i, Variety.Cover.Tiny 𝓖.factor.H (1 / (k + 1)) (T i)) ∧ ∃ Q : Finset W.F, Q.card ≤ 2 * ncard S ∧
    Under (C.Field H.hom) (1 / (k + 1) + 1 / (k + 1)) (tens (term W.x '' t) (W.ratio j '' S)) (tens Q (tensAll (fun i => H.f i '' T i) Finset.univ.toList))
  refine (eventually_models_pairwise_piece (p := fun B B' => ∀ t ∈ {t | t.Finite ∧ t ⊆ padTerms B}, ∀ S ∈ {S : Set W.E | S.Finite ∧ S ⊆ B.V}, ∀ j k, (∃ T, good t S j k T) →
    ∃ T, good t S j k T ∧ ∀ i, 𝒩 (T i) B') fun B => ?_).mono fun A known Y ε q V v => ?_
  · simp only [eventually_countable_ball (countable_setOf_finite_subset (countable_padTerms B)), eventually_countable_forall, eventually_imp_distrib_left,
      eventually_countable_ball (countable_setOf_finite_subset (s := (B.V : Set W.E)) (inferInstanceAs (Countable B.V)))]
    exact fun _ _ _ _ _ _ ⟨T, h⟩ => (eventually_all.2 fun i => sure (T i)).mono fun _ k => ⟨T, h, k⟩
  obtain ⟨k, l⟩ := exists_nat_one_div_lt (div_pos q three_pos)
  have pos : (0 : ℝ) < 1 / (k + 1) := by positivity
  obtain ⟨η, z, rows⟩ := H.exists_rows const (fun a => ⟨_, C.emb_compatibility _ a⟩) pos
  refine (eventually_thin Y (lt_min (div_pos z three_pos) pos)).mono fun N ⟨m, t, sub, thin, under⟩ => ?_
  obtain ⟨S, ne, mem, inj, box⟩ := W.exists_box const (V₀ := lower H C) (forall_mem_image.2 fun ρ i =>
    let u := (Pi.isUnit_iff.2 (H.base.isUnit_unit ρ)).unit
    ⟨⟨_, C.emb_x _ ⟨ρ, i⟩⟩, u.map ((ofFEmb H.hom.emb).toRingHom.compLeft ℕ).toMonoidHom, H.hom.mono (H.base.𝓚.mono_unit _ ρ), fun j => ⟨_, C.emb_compatibility _ (u⁻¹.1 j)⟩⟩) z pos
      (thin.mono (min_le_left ..)) fun _ i => (sub i).1
  have narrow : Tendsto (W.ratio · '' S) late ((A.piece m).chart.variety.sections 0) := by
    classical
    refine Finset.induction_on' (motive := fun S : Finset W.E => Tendsto (W.ratio · '' S) late ((A.piece m).chart.variety.sections 0)) S
      (fun U u => mem_map.2 <| univ_mem' fun _ => by simpa using (A.piece m).chart.variety.one_mem_sections ((A.piece m).chart.variety.eventually_span u) 1 ∅ finite_empty (by simp)) fun φ _ i _ _ h => ?_
    simpa [image_insert_eq, Source.ratio, Function.comp_def] using (A.piece m).chart.variety.tendsto_union.comp (((A.piece m).quot (neg_mem (mem i))).prodMk h)
  obtain ⟨j, ⟨M, tiny, Q, card, h⟩, v⟩ := (box.and (narrow (Model.sections_le_systems (X := Y.model) (n := m) (Q := 0) .zero v))).exists
  obtain ⟨T, ⟨tiny, Q, card, h⟩, known⟩ := known m _ m.lt_succ_self t ⟨thin.1, sub⟩ S ⟨toFinite _, mem⟩ j k <| (rows M tiny).imp fun T => .imp_right fun u =>
    ⟨Q, by simpa, h.trans (((under_of_span subset_span).tens u).mono (zero_add _).le)⟩
  exact ⟨m, j, S, ⟨ne, mem, inj⟩, v, Q, T, by simpa using card, fun i => ⟨(tiny i).weaken (by linarith), known i⟩,
    ((((under.mono (min_le_right ..)).enlarge const).tens (under_of_span subset_span)).trans h).mono (by linarith)⟩

end Counted
end FormsAsCovers.Summit
