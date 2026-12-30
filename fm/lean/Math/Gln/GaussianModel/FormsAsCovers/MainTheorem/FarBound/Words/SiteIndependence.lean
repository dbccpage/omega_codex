import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.Sites

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Set Orders Pair
open scoped ENNReal

variable {K Φ G : Type} [OpField K] [OpField Φ] [Consts K Φ] {Λ : Degrees K Φ} {A : Subring Φ} {Q : Set Site} {P : Lat Λ}

theorem System.exists_keep (p : System G) : ∃ T : Set G, T.Countable ∧ p.subst (keep T) = p := by
  choose s _ h using fun y : FreeRing G => exists_finset (mem_polys y)
  refine ⟨⋃ (k : Option p.κ) (i), s (k.elim p.a p.b i), countable_iUnion fun _ => countable_iUnion fun _ => Finset.countable_toSet _, ?_⟩
  exact congrArg₂ System.mk (funext fun i => keep_eq (polys_mono (subset_iUnion₂_of_subset none i le_rfl) (h _)))
    (funext₂ fun k i => keep_eq (polys_mono (subset_iUnion₂_of_subset (some k) i le_rfl) (h _)))

theorem Lat.Between.exists_letters {Z} (z : P.Between Z) (t : Λ.IsTame A) : ∃ C ⊆ (A : Set Φ), C.Countable ∧ P.span A Z ≤ (length _).closure (times P.φ C Z) := by
  classical
  have (n m : ℕ) : ∃ s : Finset A, length P.V (times P.φ A (P.row n ⊓ Z)) (s.sup fun a => (P.row n ⊓ Z).map (P.φ a)) < (m : ℝ≥0∞)⁻¹ := by
    rw [← iInf_lt_iff, ← Small.length_iSup (.mono (P.span_ne t inf_le_left) (Gauge.le_closure ..)), times, iSup_subtype']; simp
  choose s h using this
  refine ⟨Subtype.val '' ⋃ (n) (m), (s n m : Set A), image_subset_iff.2 fun a _ => a.2, (countable_iUnion fun _ => countable_iUnion fun _ => Finset.countable_toSet _).image _,
    (Gauge.closure_mono _ (times_le.2 fun x m v i => ?_)).trans (Gauge.closed_closure ..).closure_eq.le⟩
  obtain ⟨n, k⟩ := (Submodule.mem_iSup_of_directed _ P.mono.directed_le).1 (z.hi i)
  refine (Gauge.le_closure_iff _).2 (nonpos_iff_eq_zero.1 (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun m => (Gauge.anti_right _ ?_).trans (h n m).le))
    (mem_times (φ := P.φ) (L := A) (Z := P.row n ⊓ Z) m ⟨k, i⟩)
  exact Finset.sup_le fun a i => Submodule.map_le_iff_le_comap.2 fun v j => mem_times (φ := P.φ) (L := Subtype.val '' ⋃ (n) (m), (s n m : Set A)) ⟨a, mem_iUnion₂.2 ⟨n, m, i⟩, rfl⟩ j.2

theorem Lat.type_move [Serves K Φ] (t : Λ.IsTame A) {J : Site ↪ Site} (c : Q.Countable) (fix : ∀ t ∈ Q, J t = t) {x : G → Φ} {w : G → Module.End P.V.R P.N}
    (comm : ∀ g y, Lies Qᶜ y → Commute (w g) (P.φ y)) (a : ∀ g, P.φ (x g) + w g ∈ (P.pair t).ring) (b : ∀ g, (P.move J).φ (x g) + w g ∈ ((P.move J).pair t).ring) :
    ((P.pair t).ops fun g => P.φ (x g) + w g).type = (((P.move J).pair t).ops fun g => (P.move J).φ (x g) + w g).type := funext fun p => by
  obtain ⟨T, count, eq⟩ := p.exists_keep
  obtain ⟨⟨⟨_, s₁, c₁, l₁⟩, _, s₂, c₂, l₂⟩, ⟨_, s₃, c₃, l₃⟩, _, s₄, c₄, l₄⟩ := And.intro (And.intro (P.between_hi.exists_letters t) (P.between_lo.exists_letters t))
    (And.intro ((P.move J).between_hi.exists_letters t) ((P.move J).between_lo.exists_letters t))
  obtain ⟨y, cover⟩ := countable_iff_exists_subset_range.1 ((count.image x).union ((c₁.union c₂).union (c₃.union c₄)))
  choose S _ small lies using fun n => (Nominal.lies (y n)).exists_countable
  obtain ⟨g, same⟩ := Site.exists_extend (c.union (countable_iUnion small)) J.injective.injOn
  obtain ⟨_, ⟨θ, rfl⟩, l, e⟩ := Serves.out (K := K) (F := Φ) g Q y c fun t i => (same t (.inl i)).trans (fix t i)
  let u := Units.map (P.φ.comp (emb K Φ : K →+* Φ)).toMonoidHom θ
  have conj {z} (m : z ∈ range y) : SemiconjBy u.1 (P.φ z) ((P.move J).φ z) := by
    obtain ⟨n, rfl⟩ := m
    exact (congrArg (SemiconjBy u.1 _ <| P.φ ·) (move_eq J (lies n) fun t i => same t (.inr (mem_iUnion_of_mem n i)))).mpr (SemiconjBy.map (e n) P.φ)
  have span {φ ψ : Φ →+* Module.End P.V.R P.N} {f C Z} (s : C ⊆ (A : Set Φ)) (h : ∀ z ∈ C, SemiconjBy f (φ z) (ψ z)) (k : ∀ v ∈ Z, f v ∈ Z) :
      (length P.V).closure (times φ C Z) ≤ (word (length P.V) ψ A Z).comap f := closure_le_comap <| Gauge.eq_zero _ <| Submodule.map_le_iff_le_comap.2 <|
    times_le.2 fun z m v i => by rw [Submodule.mem_comap, ← Module.End.mul_apply, (h z m).eq]; exact mem_times (φ := ψ) (s m) (k v i)
  have there : Takes (P.pair t) ((P.move J).pair t) u := ⟨l₁.trans (span s₁ (fun _ m => conj (cover (by simp [m]))) (P.between_hi.stable (Λ.const 0 θ))),
    l₂.trans (span s₂ (fun _ m => conj (cover (by simp [m]))) (P.stable (Λ.const 0 θ)))⟩
  have back : Takes ((P.move J).pair t) (P.pair t) ↑u⁻¹ := ⟨l₃.trans (span s₃ (fun _ m => (conj (cover (by simp [m]))).units_inv_symm_left) (P.between_hi.stable (Λ.const 0 ↑θ⁻¹))),
    l₄.trans (span s₄ (fun _ m => (conj (cover (by simp [m]))).units_inv_symm_left) (P.stable (Λ.const 0 ↑θ⁻¹)))⟩
  have inv : Function.LeftInverse (Pair.map back) (Pair.map there) := (cls_surjective _).forall.2 fun v => congrArg (P.pair t).cls (Subtype.ext congr($(u.inv_mul) v.1))
  have onto := codim_onto (Pair.map there) ((cls_surjective _).forall.2 fun v => ⟨Pair.map back (cls _ v), congrArg (cls _) (Subtype.ext congr($(u.mul_inv) v.1))⟩)
  rw [← eq, ← Ops.type_mask, ← Ops.type_mask]
  refine (congrFun · p) <| (Ops.IsHom.mask (S := T) (X := (P.pair t).ops fun g => P.φ (x g) + w g) (Y := ((P.move J).pair t).ops fun g => (P.move J).φ (x g) + w g)
    (f := Pair.map there) fun s m => (cls_surjective _).forall.2 fun v => ?_).type_eq ⟨onto.le, ?_⟩
  · refine (congrArg (Pair.map there) (act_cls (a s) v)).trans (.trans ?_ (act_cls (b s) ⟨_, there.1 v v.2⟩).symm)
    exact congrArg (cls _) (Subtype.ext (LinearMap.congr_fun ((conj (cover (.inl ⟨s, m, rfl⟩))).add_right (comm s _ (lies_emb l)).symm) v.1))
  · have := codim_eq (Pair.map there)
    rw [LinearMap.ker_eq_bot.2 inv.injective, Bound.Flat.Mod.dim_bot] at this
    linarith

end FormsAsCovers.Summit.Far.Words
