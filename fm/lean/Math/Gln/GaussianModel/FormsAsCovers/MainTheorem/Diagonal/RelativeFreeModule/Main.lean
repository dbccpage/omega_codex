import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.FlatProduct
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.LatticeLimit

noncomputable section

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Seeds Model
open MulOpposite (op)
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Submodule (span subset_span span_le mem_sup)
open scoped Pointwise ENNReal

local notation "I" => ℕ × ℕ × ℕ

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {D : P → ℝ} {ε : ℝ}

theorem Seeds.spare_smul {F : Type} [OpField F] (γ : 𝔖) (s : F) : spare γ • ev s = ev (γ • s) ∧ spare γ • od s = od s := by
  rw [← move_eq γ.toEmbedding (Nominal.lies s) (g := γ) fun _ _ => rfl]
  exact ⟨(smul_move (by simp) s).trans (move_move' ..).symm, smul_move (by simp) s⟩

theorem Seeds.spare_rest {F : Type} [OpField F] (γ : 𝔖) (s : F) : spare (spare γ) • Free.rest s = Free.rest s := by
  set g := spare (spare γ)
  obtain ⟨T, c, lies⟩ := exists_lies (Free.rest s, g • Free.rest s)
  obtain ⟨θ, unit, off, e⟩ := OpField.swaps g (T \ range (even.trans even)) (fun _ => Free.rest s) (c.mono sdiff_subset) fun t m => by
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t
    · obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t
      exacts [(m.2 ⟨t, rfl⟩).elim, by simp [g]]
    · simp [g]
  obtain ⟨k, fix, l⟩ := Free.exists_into c off (even.trans even)
  replace l := l.mono (union_subset (fun _ m => by_contra (m.2 ⟨m.1, ·⟩)) le_rfl)
  obtain ⟨A, sub, count, l⟩ := l.exists_countable
  obtain ⟨j, ej⟩ := Site.exists_extend (count.preimage (even.trans even).injective) (even.trans even).injective.injOn
  have same : ev (ev (j⁻¹ • k • θ)) = k • θ := (move_move' ..).trans ((move_eq _ ((l.image j⁻¹).mono (image_subset_iff.2 fun _ m => by
    obtain ⟨t, rfl⟩ := sub m; rwa [mem_preimage, ← ej t m, Equiv.Perm.coe_inv, j.symm_apply_apply])) ej).trans (smul_inv_smul ..))
  replace e := congr(k • $(e 0))
  rw [smul_mul', smul_mul', (lies_prod.1 lies).1.fixed fix, (lies_prod.1 lies).2.fixed fix, ← same, (Free.rest_spec _ s).2.2.eq, same] at e
  exact ((unit.map (MulSemiringAction.toRingHom 𝔖 F k)).mul_right_cancel e).symm

theorem mk_mem_secs' (c : IsConvex D) {z : ℕ × ℕ → X.F} : mk₂ z ∈ secs X D ↔ Tendsto (X.self.embed <| z ·) iteratedPairUltrafilter (X.self.nearby D) := by
  have e : termwise X (mk₂ z) = mk₃ fun q => X.self.embed (z (outer q)) := by simp [termwise, mk₂_apply, mk₃_apply]; rfl
  have same {l : Filter X.self.Fn} : Tendsto (fun q => X.self.embed (z (outer q))) tripleUltrafilter l ↔ Tendsto (X.self.embed <| z ·) iteratedPairUltrafilter l :=
    ⟨fun h _ m => (eventually_outer.1 (h m)).mono fun _ h => h.exists.choose_spec, (·.comp tendsto_outer)⟩
  rw [mem_sections_iff_termwise, Over.mem_wideSec c, e]
  exact ⟨fun ⟨a, e, h⟩ => same.1 (Over.nearby_congr h (mk₃_eq_iff.1 e)), fun h => ⟨_, rfl, same.2 h⟩⟩

theorem mk_mem_secs_iff_tendsto (c : IsConvex D) {z : ℕ × ℕ → X.F} : mk₂ z ∈ secs X D ↔ Tendsto (fun i => ({z i} : Set X.F)) iteratedPairUltrafilter (X.systems D) := by
  rw [mk_mem_secs' c, tendsto_systems]
  refine ⟨fun h ε p => (h.eventually (Over.nearby_cleared c (X.isBig_first.smul p).1 (X.isBig_first.smul p).3 p)).mono fun i h => ⟨finite_singleton _, by rwa [image_singleton]⟩,
    fun h => (Over.hasBasis_nearby D).tendsto_right_iff.2 fun ε p => (h ε p).mono fun i h => ?_⟩
  obtain ⟨T, count, lies⟩ := exists_lies (X.self.embed (z i))
  obtain ⟨_, ⟨τ, m, rfl⟩, off, y, large, small, h⟩ := h.2.fresh (h.1.image _).countable count
  obtain ⟨_, ⟨β, k, rfl⟩, w, e⟩ := mem_share.1 (h _ ⟨_, rfl, rfl⟩)
  rw [← (commute_of_lies lies off).eq] at e
  exact ⟨τ, m, β, k, large, (congrArg _ e).trans_le ((rank_mul_le_left ..).trans small)⟩

theorem tendsto_terms (c : IsConvex D) {A : Set (ℕ × ℕ → X.F)} (f : A.Finite) (h : ∀ z ∈ A, mk₂ z ∈ secs X D) : Tendsto (fun i => (· i) '' A) iteratedPairUltrafilter (X.systems D) := by
  induction A, f using Finite.induction_on with
  | empty => exact systems_span ((mk_mem_secs_iff_tendsto (z := 0) c).1 (by simp)) (by simp)
  | @insert z A _ _ ih => simpa [image_insert_eq] using systems_union ((mk_mem_secs_iff_tendsto c).1 (h z (.inl rfl))) (ih (h · <| .inr ·))

namespace Fibration.Seed

variable {B : Fibration X} (Z : B.Seed) (S : B.Square) {A : Set (ℕ × ℕ → X.F)} {V : ℕ × ℕ → Set X.F}

abbrev AmbientModule₂ : Type := Ambient X.F S.G tripleUltrafilter (Z.κ ·.2.2)

abbrev vec : (I → S.G) →+ Z.AmbientModule₂ S := S.vec _

def gens : Set (Z.AmbientModule₂ S) := (fun z => Z.vec S (S.x <| Free.rest <| z ·)) '' {z : I → X.F | ∀ q, z q ∈ span X.kᵐᵒᵖ (ev '' Z.A q.2.2)}

@[reducible] def pairing : Pairing X :=
  letI : Module (UltraPower (UltraPower S.G late) late) (Z.AmbientModule₂ S) := .compHom _ (ev.comp (raise (F := S.G)).toRingHom)
  { E := UltraPower (UltraPower S.G late) late
    Φ := UltraPower X.F tripleUltrafilter
    U := Z.AmbientModule₂ S
    comm := ⟨fun f => smul_comm (ev (raise f))⟩
    x := twice S.x
    y := twice S.y
    ι := raise
    consts := (emb (UltraPower X.k tripleUltrafilter) _).toRingHom.range
    wide E := ⋃ b : ℕ, ⋃ _ : (b : ℝ) • B.Z ≤ E, B.wide b
    seed := image2 (op · • ·) ((emb (UltraPower X.k tripleUltrafilter) (UltraPower X.F tripleUltrafilter)).toRingHom.range : Set (UltraPower X.F tripleUltrafilter)) (Z.gens S) }

instance : Module (UltraPower (UltraPower S.G late) late) (Z.AmbientModule₂ S) := (Z.pairing S).left

instance : SMulCommClass (UltraPower (UltraPower S.G late) late) (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ (Z.AmbientModule₂ S) := (Z.pairing S).comm

theorem smul_vec (f : ℕ × ℕ → S.G) (z) : mk₂ f • Z.vec S z = Z.vec S fun q => ev (ev (f (outer q))) * z q := by
  change ev (raise (mk₂ f)) • Z.vec S z = _
  rw [raise_mk, ev_mk, S.mk_smul_vec]

theorem x_rest (z) : S.x (Free.rest z) = Free.rest (S.x z) := by simp [Free.rest, map_smul]

theorem isPlain : (Z.pairing S).IsPlain (UltraPower X.k tripleUltrafilter) (Z.gens S) := by
  refine ⟨rfl, rfl, mk₂_surjective.forall.2 fun s => forall_mem_image.2 fun z _ => ?_, mk₂_surjective.forall.2 fun c => ?_,
    mk₂_surjective.forall.2 fun c => ⟨.mk tripleUltrafilter (c <| outer ·), ?_⟩, fun c _ _ m => ?_, fun γ => ?_⟩
  · change twice S.y _ • Z.vec S _ = op (ev (ev (raise (mk₂ s)))) • Z.vec S _
    simp only [twice_mk, smul_vec, raise_mk, ev_mk, S.op_vec, map_ev, x_rest, (Free.rest_spec _ _).2.2.eq]
  · change twice S.x _ = twice S.y _
    simp only [emb_mk₂, twice_mk, S.x_emb]
  · change emb _ _ _ = raise _
    rw [emb_mk₂, raise_mk, emb_mk]
  · obtain ⟨b, l, m⟩ := mem_iUnion₂.1 m
    exact mem_iUnion₂.2 ⟨b, l, const_mul_wide c m⟩
  obtain ⟨τ, e⟩ : ∃ τ : Z.AmbientModule₂ S →+ Z.AmbientModule₂ S, ∀ z, τ (Z.vec S z) = Z.vec S (spare (spare γ) • z ·) :=
    ⟨(Z.vec S).liftOfSurjective S.vec_surjective ⟨(Z.vec S).comp (DistribSMul.toAddMonoidHom (I → S.G) (spare (spare γ))), fun z m =>
      S.vec_eq_zero.2 ((S.vec_eq_zero.1 m).congr fun q => by rw [← excess_copy (spare (spare γ))]; simp [spare_smul])⟩, AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _⟩
  refine ⟨τ, mk₂_surjective.forall.2 fun f => S.vec_surjective.forall.2 fun z => ?_,
    (UltraPower.mk_surjective _).forall.2 fun φ => S.vec_surjective.forall.2 fun z => ?_, forall_mem_image.2 fun z _ => ?_⟩
  · simp only [smul_mk₂, smul_vec, e, smul_mul', spare_smul]
  · simp only [UltraPower.smul_mk, S.op_vec, e, smul_mul', map_smul]
  · simp only [e, x_rest, spare_rest]

abbrev times (V : ℕ × ℕ → Set X.F) (q : I) : Set X.F := tens (V (outer q)) (Z.A q.2.2)

abbrev lim (V : I → Set X.F) : Submodule (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ (Z.AmbientModule₂ S) := Ambient.of _ _ _ (S.x '' V ·)

theorem lim_mono {V W : I → Set X.F} (h : ∀ q, V q ⊆ W q) : Z.lim S V ≤ Z.lim S W := Ambient.lim_mono fun q => by gcongr; exact image_mono (h q)

theorem vec_mem {V : I → Set X.F} {w : I → X.F} (m : ∀ q, w q ∈ span X.kᵐᵒᵖ (ev '' V q)) : Z.vec S (S.x <| w ·) ∈ Z.lim S V :=
  S.mem_of.2 ⟨_, fun q => by simpa only [image_image, map_ev] using S.mem_span (span_tower B.ground_le (m q)), rfl⟩

theorem exists_terms {u} : u ∈ (Z.pairing S).part (mk₂ '' A) (Z.pairing S).seed →
    ∃ w : I → X.F, (∀ q, w q ∈ span X.kᵐᵒᵖ (ev '' Z.times (fun i => (· i) '' A) q)) ∧ Z.vec S (S.x <| w ·) = u := by
  rintro ⟨_, ⟨a, i, rfl⟩, _, ⟨_, ⟨c, rfl⟩, _, ⟨z, m, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨c, rfl⟩ := UltraPower.mk_surjective _ c
  refine ⟨fun q => op (c q) • (ev (ev (a (outer q))) * Free.rest (z q)), fun q => Submodule.smul_mem _ _ (Submodule.span_mono ?_ (mul_mem_span _ (Free.rest_mem (m q)))), ?_⟩
  · rintro _ ⟨_, ⟨_, ⟨b, j, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, mul_mem_tens ⟨a, i, rfl⟩ j, by rw [map_mul, (Free.rest_spec b 0).1]⟩
  · change _ = twice S.x _ • op (emb _ (UltraPower X.F tripleUltrafilter) _) • Z.vec S _
    simp [twice_mk, emb_mk, S.op_vec, smul_vec, S.x_emb, mul_assoc]

theorem exists_finite {L} (sub : L ⊆ (Z.pairing S).lat D) (f : L.Finite) :
    ∃ A : Set (ℕ × ℕ → X.F), A.Finite ∧ (∀ z ∈ A, mk₂ z ∈ secs X D) ∧ L ⊆ (Z.pairing S).part (mk₂ '' A) (Z.pairing S).seed := by
  have this (u) (m : u ∈ L) := mk₂_surjective.exists.1 (sub m)
  choose! z m h using this
  exact ⟨_, f.image z, forall_mem_image.2 m, fun u i => ⟨_, ⟨_, ⟨u, i, rfl⟩, rfl⟩, h u i⟩⟩

theorem exists_eventually_few_tensor (c : IsConvex D) : ∃ s, ∀ η > 0, ∀ᶠ V in X.systems D, ∀ᶠ m in late, HasFewFunctions B.L η (s * Z.κ m) (tens V (Z.A m)) :=
  let ⟨_, s, _, _, h⟩ := Z.sharp c one_pos
  ⟨s, fun η p => (h η p).mono fun _ h => (h _ univ_mem).mono fun _ ⟨_, sub, _, b, _⟩ => b.hasFewFunctions_of_bounded.of (.of_subset (tens_mono sub le_rfl))⟩

theorem exists_dimLe (c : IsConvex D) : ∃ s, ∀ ⦃V⦄, Tendsto V iteratedPairUltrafilter (X.systems D) → DimLe X.F tripleUltrafilter (Z.κ ·.2.2) (S.x '' Z.times V ·) (fun _ => ∅) s :=
  (Z.exists_eventually_few_tensor c).imp fun _ h _ t => S.dimLe (Z.pos ·.2.2) fun η p => eventually_outer.2 (t.eventually (h η p))

theorem finite_gen (c : IsConvex D) : Rk ((Z.pairing S).gen D) ⊥ ≠ ∞ := by
  obtain ⟨s, h⟩ := Z.exists_dimLe S c
  rw [Pairing.Rk_gen, Submodule.span_eq_iSup_of_singleton_spans]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := s)) (gauge_biSup_le _ fun L sub f => ?_)
  obtain ⟨A, f, m, sub⟩ := Z.exists_finite S sub f
  exact le_trans (Rk.mono (iSup₂_le fun u i => span_le.2 (singleton_subset_iff.2 (let ⟨_, m, e⟩ := Z.exists_terms S (sub i); e ▸ Z.vec_mem S m))) Ambient.of_empty.le)
    (Ambient.Rk_of_le (h (tendsto_terms c f m)))

theorem isFree : (Z.pairing S).IsFree := (Z.isPlain S).isFree (Z.finite_gen S)

theorem exists_hasBases (c : IsConvex D) (p : 0 < ε) : ∃ b, (Z.pairing S).HasBases (UltraPower X.k tripleUltrafilter) (B.wide b) D ε := by
  obtain ⟨b, s, δ, δ0, h⟩ := Z.sharp c p
  refine ⟨b, fun L sub f => ?_⟩
  obtain ⟨A, f, m, sub⟩ := Z.exists_finite S sub f
  have (C : Pads X.k B.V) (D) : (C.sections D).IsCountablyGenerated := inferInstance
  obtain ⟨W, basis⟩ := @exists_antitone_basis _ _ (this B.chart.variety.toPads ((b : ℝ) • B.cube))
  obtain ⟨N, k⟩ := exists_diagonal_choice_eventually (p := fun k q (N : Finset X.F) => letI V := tens ((· (outer q)) '' A ∪ N) (Z.A q.2.2)
    B.Bounded (W k) (1 / (k + 1)) (s * Z.κ q.2.2) V ∧ ¬HasFewFunctions B.L δ ((s - ε) * Z.κ q.2.2) V) fun j =>
    eventually_outer.2 (((tendsto_terms c f m).eventually (h _ (Nat.one_div_pos_of_nat (n := j)))).mono fun i h => (h _ (basis.mem j)).mono fun m ⟨N, sub, f, b, no⟩ =>
      ⟨f.toFinset, fun k l => by
        rw [f.coe_toFinset, union_eq_right.2 (by exact sub)]; exact ⟨b.under (.of_subset le_rfl) ((zero_add _).trans_le (Nat.one_div_le_one_div l)) (basis.2 l), no⟩⟩)
  have bound (η : ℝ) (z : η > 0) (U) (m : U ∈ B.chart.variety.sections ((b : ℝ) • B.cube)) :
      ∀ᶠ q in tripleUltrafilter, B.Bounded U η (s * Z.κ q.2.2) (tens ((· (outer q)) '' A ∪ N q) (Z.A q.2.2)) :=
    let ⟨j, l, sub⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const z).and (basis.eventually_subset m)).exists
    (k j).mono fun _ h => h.1.under (.of_subset le_rfl) ((zero_add _).trans_le l) sub
  obtain ⟨n, u, e, sum, le, coef⟩ := S.exists_free (Z.pos ·.2.2) bound
  have low := (S.le_Rk (Z.pos ·.2.2) (fun q => finite_tens ((f.image _).union (N q).finite_toSet) (Z.finite _))
    (S.dimLe (Z.pos ·.2.2) fun η z => (bound η z _ univ_mem).mono fun _ => Bounded.hasFewFunctions_of_bounded) δ0 ((k 0).mono fun _ h => h.2)).trans (Rk.mono_left le)
  obtain ⟨v, a, sum, same⟩ := exists_sharp (Φ := UltraPower X.F tripleUltrafilter) u e (δ := .ofReal ε) (by grw [sum, ← low, ← ENNReal.ofReal_add_le, sub_add_cancel]) (span _ L)
  refine ⟨n, v, a, sum, fun x i => ?_⟩
  obtain ⟨w, m, rfl⟩ := Z.exists_terms S (sub i)
  obtain ⟨c, wide, eq⟩ := coef w fun q => Submodule.span_mono (image_mono (tens_mono subset_union_left le_rfl)) (m q)
  exact ⟨c, wide, eq.trans (same c (eq ▸ subset_span i))⟩

theorem exists_isFlat (E : Base X) (m : B.Z ∈ E.cone) : ∃ c : (P → ℝ) → ℝ → E.cone, ∀ {R N : Type} [Ring R] [AddCommGroup N] [Module R N] [Module (Z.pairing S).Φ N]
    [SMulCommClass (Z.pairing S).Φ R N] (G : Gauge R), ((Z.pairing S).product R N).IsFlat G E c := by
  choose! b h using fun D (ε : ℝ) (c : IsConvex D) (p : 0 < ε) => Z.exists_hasBases S c (half_pos p)
  exact ⟨fun D ε => ⟨_, E.cone.smul_mem (b D ε).cast_nonneg m⟩, fun G => (Z.isPlain S).isFlat G (Z.finite_gen S) E fun c p L sub f =>
    let ⟨n, u, e, sum, k⟩ := h _ _ c p L sub f
    ⟨n, u, e, sum, fun v m => (k v m).imp fun _ k => ⟨fun j => mem_iUnion₂.2 ⟨_, le_rfl, k.1 j⟩, k.2⟩⟩⟩

end Fibration.Seed

end FormsAsCovers.Summit.Diagonal
