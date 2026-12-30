import Gln.GaussianModel.Arakelov.Transfer.ColonIdeals

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace Arakelov.Transfer
open Filter Topology GaussianVarieties GaussianCohomology RamanujanBound GaussianFoundations.Laurent Matrix
open Maass (Scale)
open GaussianFoundations (Site)
open RankTwoForms.Planes (Adm)
open Fintype (card)
variable {τ : Scale} {F R Λ J : Type} [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] [Fintype Λ] [Fintype J] {γ : Germs F R}
  {S : Blocks} {X : Variety Qbar} [e : Embedded X S] {d : ℕ} {𝔉 : Digit.Frame X d} {g g' : τ → X.G} {a : S.ι → ℝ}

theorem isMark_spanned {𝔽 : Type} [Ring 𝔽] [Norm 𝔽] [Neumann 𝔽] (ρ : Realisation τ γ 𝔽) (l) (P : Place Λ fun i => 𝔉.V (g i)) (Q : Place Λ fun i => 𝔉.V (g' i)) (m : S.Mark)
    (short : Digit.ShortDeg τ.N g := by first | exact .smul .refl _ | exact Degrees.short _ _) (short' : Digit.ShortDeg τ.N g' := by first | exact .smul .refl _ | exact Degrees.short _ _) :
    IsMark ρ.legs l P Q m (spanned ρ.legs l P Q m) := ⟨le_rfl, fun {r} h => le_of_forall_pos_le_add fun ε pos => by
  classical
  obtain ⟨B, le, fg, near⟩ := exists_fg_near (spanned ρ.legs l P Q m) pos
  rw [spanned, iSup_subtype', iSup_subtype'] at le
  obtain ⟨s, le⟩ := IsCompactElement.exists_finset_of_le_iSup (B.fg_iff_compact.1 fg) _ le
  let A (i) : Matrix (s × _) _ Qbar := of fun p => 𝔉.mat (g i) (g' i) (p.1.1.1.1 i) p.2
  have row (f k) : ρ.legs.mat l (P.copies s) Q A (f, k) = ρ.legs.mat l P Q (fun i => 𝔉.mat _ _ (f.1.1.1 i)) k := funext fun _ => congrArg ρ.legs.op <| Legs.mk_congr fun i => by
    rw [Place.stage_apply, Place.stage_apply, Fintype.sum_prod_type, Fintype.sum_eq_single f] <;> simp +contextual [A]
  have adm : Entries Adm A := .cases (f := fun (f : s) i => 𝔉.mat (g i) (g' i) (f.1.1.1 i)) (fun f => f.1.1.2.elim fun y ⟨d, k⟩ => Digit.entries_of (f := fun i => 𝔉.mat _ _ (y i))
    (digits₂_iff.2 (𝔉.mat_digits _ _ (short.comp _) (short'.comp _) (d.comp _))) (k.mono fun _ => congrArg _) fun _ _ => admissible_iff_adm.1) fun _ p _ => ⟨p.1, _, _, rfl⟩
  refine (sub_le_iff_le_add.1 near.le).trans (add_le_add ((realModuleDim_mono (le.trans (iSup₂_le fun f m => ?_))).trans (ρ.rank_le l (P.copies s) Q adm ?_)) le_rfl)
  · rw [range_vecMulLinear, range_vecMulLinear]; exact Submodule.span_mono (Set.range_subset_iff.2 fun k => ⟨_, row ⟨f, m⟩ k⟩)
  filter_upwards [h, eventually_all.2 fun f : s => f.1.2] with i h k
  grw [← h, GaussianVarieties.Transfer.rank_rows, range_vecMulLinear]
  refine dim_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun p => ?_))
  change ∑ q, 𝔉.cov _ q _ • _ ∈ mark X m _
  rw [𝔉.sum (X.mul_mem (𝔉.vec_mem ..) (k p.1).1 (by simp))]; exact Ideal.mul_mem_left _ _ (k p.1).2⟩

theorem eventually_colon (basis : 𝔉.IsBasis) (legs : ∀ t : ℝ, S.vol (S.units t) = t ^ card Λ) (m : J → S.Mark) (a : S.ι → ℝ) : ∀ᶠ b : ℕ in atTop,
    ∀ {τ : Scale} {𝔽 : Type} [Ring 𝔽] [Norm 𝔽] [Neumann 𝔽] (ρ : Realisation τ γ 𝔽) (l) {g g' : τ → X.G} (P : Place Λ fun i => 𝔉.V (g i)) (Q : Place Λ fun i => 𝔉.V (g' i)) {Z : J → _},
      HasRates g a → (∀ᶠ i in τ.𝒰, g' i = g i + b • e.degree fun k => (S.units (τ.N i) k : ℕ)) → (∀ j, IsMark ρ.legs l P Q (m j) (Z j)) →
        (∀ j, Tendsto (fun i => (Module.finrank Qbar (ordinary 𝔉 (m j) (τ.N i) (g' i)) / τ.N i ^ card Λ : ℝ)) τ.𝒰 (𝓝 (rdim 𝔽 (Z j)))) ∧
        (∀ j, Tendsto (fun i => (Module.finrank Qbar (ordinary 𝔉 (m j) (τ.N i) (g i)) / τ.N i ^ card Λ : ℝ)) τ.𝒰 (𝓝 (rdim 𝔽 (colon ρ.legs l P Q b (Z j))))) ∧ ∀ {α : Type} [Fintype α] (f : J → α → F),
          rdim 𝔽 (solutions (colon ρ.legs l P Q b ⊤) (fun j => colon ρ.legs l P Q b (Z j)) (ρ.coef <| f · ·)) = γ.dim (.range fun j => (m j, f j)) a := by
  classical
  choose G high using fun j k => exists_powers (m j k) (S.moving k)
  filter_upwards [eventually_all.2 fun j => eventually_all.2 (high j)] with D high τ 𝔽 _ _ _ ρ l g g' P Q Z rates eq marks
  obtain ⟨K, hK⟩ := (eventually_all.2 fun k => tendsto_natCast_atTop_atTop.eventually_ge_atTop (D + a k + 1)).exists
  obtain ⟨E, simple⟩ := exists_expansion (σ := Λ) (S := S) (pow_right_injective₀ (a := (2 : ℝ)) two_pos (by simp) (by
    simp [← legs, Blocks.vol, Blocks.units, Blocks.dim, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_filter]; exact Finset.prod_subtype _ (by simp) _)) K fun k => Finset.univ.biUnion (G · k)
  obtain ⟨l, rfl⟩ : ∃ l' : Spare ⊕ Λ ↪ Site, .trans .inr l' = l :=
    (exists_fresh_legs Spare (Set.countable_range l)).elim fun s h => ⟨⟨_, s.2.sumElim l.2 fun a b k => h a ⟨b, k.symm⟩⟩, rfl⟩
  let u := Sum.elim τ.N γ.n
  let U : Ruler := ⟨map .inl τ.𝒰 ⊔ map .inr γ.filter, fun i => (E.inj.choose * (K + 1) + 1) * u i,
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by simp)) (.sup (tendsto_map' τ.tendsto_N) (tendsto_map' γ.tendsto)), True⟩
  have : U.Allows S := ⟨fun _ _ => trivial⟩
  let ι : Link τ U _ := ⟨.inl, le_sup_left (α := Filter _), fun _ => rfl⟩
  let p : U → X.G := Sum.elim g fun n => e.degree fun k => ⌈a k * S.units (γ.n n) k⌉
  let h (i k) := (e.degree.symm (p i) k).toNat
  have rate (k) : if S.moving k then Tendsto (fun i => (e.degree.symm (p i) k / u i : ℝ)) U.l (𝓝 (a k)) else ∀ᶠ i in U.l, e.degree.symm (p i) k = ⌈a k⌉ := by
    have x := (rates k).2; have y := GaussianVarieties.Transfer.degrees_ceil γ a k
    split_ifs at x y ⊢
    exacts [.sup (tendsto_map' x) (tendsto_map' (y.congr (by simp [p, u]))), eventually_sup.2 ⟨x, eventually_map.2 (.of_forall (by simpa [p] using y))⟩]
  have nat (k) : ∀ᶠ i in U.l, e.degree.symm (p i) k = h i k := by
    have r := rate k; split_ifs at r
    exacts [(r.eventually_const_lt (rates k).1).mono fun _ l => (Int.toNat_of_nonneg (Int.cast_pos.1 (pos_of_mul_pos_left l (by simp))).le).symm,
      r.mono fun _ l => (Int.toNat_of_nonneg (l ▸ Int.ceil_nonneg (rates k).1.le)).symm]
  have c : U.Close _ u p h a := ⟨fun _ => rfl, (eventually_all.2 nat).mono fun _ h => e.degree.symm_apply_eq.1 (funext h), (rates · |>.1), fun k => by
    have r := rate k; split_ifs at r ⊢
    exacts [r.congr' ((nat k).mono (by simp +contextual)), EventuallyEq.trans (.symm (nat k)) r]⟩
  have c' : U.Close _ u (Sum.elim g' fun n => e.unit (D • S.units (γ.n n) + h (.inr n))) (fun i => D • S.units (u i) + h i) (D + a ·) := ⟨fun _ => rfl,
    eventually_sup.2 ⟨eventually_map.2 ((eq.and (ι.tendsto.eventually c.eq)).mono fun i k => k.1.trans (by rw [unit_add, add_comm, ← map_nsmul]; exact congrArg _ k.2)),
      eventually_map.2 (.of_forall fun _ => rfl)⟩, fun k => by have := c.pos k; positivity, fun k => by
    have r := c.rate k; split_ifs at r ⊢ with m
    exacts [(r.const_add _).congr' ((c.big.eventually_ne_atTop 0).mono (by simp +contextual [Blocks.units, m, add_div])), r.mono (by simp +contextual [Blocks.units, m])]⟩
  refine (E.transfer ι ρ l legs basis c c' high (fun j k f m => simple k f (Finset.mem_biUnion.2 ⟨j, by simp, m⟩)) ?_ P Q marks).imp_right <| .imp_right fun t α _ f =>
    tendsto_nhds_unique (t f (s := .inr) (le_sup_right (α := Filter _)) fun _ => ⟨rfl, rfl⟩) ((γ.tendsto_dim m f _ (fun _ _ => γ.mk_lift _) a).congr fun _ => congrArg _ (legs _))
  filter_upwards [c'.eq, c'.near one_pos, c.big.eventually_gt_atTop 0] with i eq near pos f m z
  obtain ⟨f, d, rfl⟩ := (e.deg_eq _).le (eq ▸ m)
  refine e.reduce_eq_zero.2 (E.inj.choose_spec _ (K * u i) (U.w i) (fun k => ?_) (by dsimp only [U]; nlinarith only [pos]) f d (jet_eq_zero.2 (by simpa using z)))
  have n := near k; split_ifs at n ⊢
  · generalize (D • S.units (u i) + h i) k = r at n ⊢; rify; grw [← hK k]; linarith [(abs_le.1 n).2]
  · exact n.trans_le (Int.ceil_le.2 (by push_cast; linarith [hK k]))

theorem eventually_solutions (basis : 𝔉.IsBasis) (legs : ∀ t : ℝ, S.vol (S.units t) = t ^ card Λ) (m : J → S.Mark) (a : S.ι → ℝ) : ∀ᶠ b : ℕ in atTop,
    ∀ {τ : Scale} {𝔽 : Type} [Ring 𝔽] [Norm 𝔽] [Neumann 𝔽] (ρ : Realisation τ γ 𝔽) (l) {g g' : τ → X.G} (P : Place Λ fun i => 𝔉.V (g i)) (Q : Place Λ fun i => 𝔉.V (g' i)) {Z : J → _},
      HasRates g a → (∀ᶠ i in τ.𝒰, g' i = g i + b • e.degree fun k => (S.units (τ.N i) k : ℕ)) → (∀ j, IsMark ρ.legs l P Q (m j) (Z j)) →
        (∀ j, Tendsto (fun i => (Module.finrank Qbar (ordinary 𝔉 (m j) (τ.N i) (g' i)) / τ.N i ^ card Λ : ℝ)) τ.𝒰 (𝓝 (rdim 𝔽 (Z j)))) ∧ ∀ {α : Type} [Fintype α] (f : J → α → F),
          rdim 𝔽 (solutions (colon ρ.legs l P Q b ⊤) (fun j => colon ρ.legs l P Q b (Z j)) (ρ.coef <| f · ·)) = γ.dim (.range fun j => (m j, f j)) a :=
  (eventually_colon basis legs m a).mono fun _ h _ _ _ _ _ ρ l _ _ P Q _ r e k => (h ρ l P Q r e k).imp_right And.right

end Arakelov.Transfer
