import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.BasePoints
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RatioDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints
noncomputable section
namespace ArtinAllFields.EF.Rat.JetComparison
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open scoped Classical ArtinAllFields.EF.LocalAtP.JetLifting
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b : ℕ} {S : D.K.Lev} {𝔶 𝔮 : Ideal (𝒰 O D.K n)} {𝔠 : Cond D.K}

theorem exists_disc {B Q ι : Type} [Finite ι] [CommRing B] [Algebra O B] [IsCNL B] [CommRing Q] [Algebra O Q] [IsCNL Q] (φ : B →ₐ[O] Q) [IsLocalHom φ]
    (z : ι → Q) (h : ∀ a, z a ∈ maximalIdeal Q) : ∃ (C : Type) (_ : CommRing C) (_ : Algebra O C) (_ : IsCNL C) (i : B →ₐ[O] C) (X : ι → C) (σ : C →ₐ[O] Q),
      IsLocalHom i ∧ IsLocalHom σ ∧ σ.comp i = φ ∧ (∀ a, σ (X a) = z a) ∧ ∀ v r, v * i r = 0 → σ v ≠ 0 → ∃ u, u * r = 0 ∧ φ u ≠ 0 := by
  obtain ⟨σ, e⟩ := exists_eval (R := Q) _ z h
  let τ := σ.toRingHom.comp (MvPowerSeries.map φ.toRingHom)
  have c (a) : τ (.C a) = φ a := (congrArg σ (MvPowerSeries.map_C ..)).trans (σ.commutes _)
  have x (a) : τ (.X a) = z a := (congrArg σ (MvPowerSeries.map_X ..)).trans (e _)
  have k := Iwasawa.Adic.series_ext ⊥ (F := (residue Q).comp (φ.toRingHom.comp MvPowerSeries.constantCoeff)) (F' := (residue Q).comp τ)
    (fun _ => Ideal.mem_bot.2 (by rw [RingHom.comp_apply, RingHom.comp_apply, MvPowerSeries.constantCoeff_X, map_zero, map_zero]))
    (fun a => congrArg (residue Q) (c a).symm) fun a => by simp [x, (residue_eq_zero_iff _).2 (h a)]
  refine ⟨MvPowerSeries ι B, inferInstance, inferInstance, {}, IsScalarTower.toAlgHom .., .X,
    ⟨τ, fun a => (congrArg τ (IsScalarTower.algebraMap_apply O B (MvPowerSeries ι B) a)).trans ((c _).trans (φ.commutes a))⟩,
    ⟨fun a u => u.map MvPowerSeries.constantCoeff⟩, ⟨fun a u => MvPowerSeries.isUnit_iff_constantCoeff.2 (.of_map φ _ (.of_map (residue Q) _
      ((congrArg (fun F => IsUnit (F a)) k).mpr (u.map (residue Q)))))⟩, AlgHom.ext c, x, fun v r m ne => ?_⟩
  by_contra! no
  exact ne ((congrArg σ (MvPowerSeries.ext fun d => no _ ((MvPowerSeries.coeff_mul_C d v r).symm.trans (congrArg _ m)))).trans (map_zero σ))

theorem descend (h : JetLifting.Based S) (q : 𝔮.IsPrime) {𝔞 : Ideal (PlainUniversalRingEmpty O D n)} (g : JetLifting.Good S 𝔞) (l : JetLifting.lifts S 𝔞 ≤ 𝔮) {r}
    (m : plainToLadder O D n r ∈ sat (JetLifting.lifts S 𝔞) 𝔮) : r ∈ sat 𝔞 (𝔮.comap (plainToLadder O D n)) := by
  obtain ⟨_, β, h⟩ := h
  obtain ⟨l₁, l₂⟩ := JetLifting.lifts_le.1 l
  obtain ⟨v, hv, m⟩ := (mem_sat q).1 m
  obtain ⟨Q, _, _, _, y, ly, ky, -⟩ := JetLifting.exists_quot (I := sols O n S) inferInstance (le_sup_left.trans l₁) q.ne_top
  have ne := ne_top_of_le_ne_top (q.comap (plainToLadder O D n)).ne_top l₂
  have ge : plainSolutionIdeal O 0 D.K.G S ≤ 𝔞 := let ⟨_, a, _, b, _⟩ := g; le_sup_left.trans (b.trans a)
  obtain ⟨B, _, _, _, π, φ, _, _, su, kπ, eφ⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (π : PlainUniversalRingEmpty O D n →ₐ[O] B) (φ : B →ₐ[O] Q),
      IsLocalHom π ∧ IsLocalHom φ ∧ Function.Surjective π ∧ RingHom.ker π = 𝔞 ∧ φ.comp π = y.comp (plainToLadder O D n) :=
    have := Fact.mk ne; have := Ideal.Quotient.nontrivial_iff.2 ne; have := (JetLifting.std_zero_G (n := n)).isCNL_quotient_plainSolutionIdeal₂ (O := O) (S := S)
    ⟨_, _, _, isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.factor_surjective ge), Ideal.Quotient.mkₐ O 𝔞,
      Ideal.Quotient.liftₐ 𝔞 (y.comp (plainToLadder O D n)) fun _ a => ky.ge (l₂ a), RankInduction₂.Rep.localMkₐ,
      ⟨Ideal.Quotient.mk_surjective.forall.2 fun x u => (u.of_map (y.comp (plainToLadder O D n)) x).map _⟩, Ideal.Quotient.mk_surjective, Ideal.mk_ker, rfl⟩
  have cm (a) : y (JetLifting.cen O β a) ∈ maximalIdeal Q := fun u => by
    obtain ⟨a | a, j⟩ := a <;> exact Ser.X_mem _ (ly.1 _ u)
  obtain ⟨C, _, _, _, i, X, σ, _, _, ei, eX, fl⟩ := exists_disc φ _ cm
  obtain ⟨s, ls, es⟩ := h.exists_lift (i.comp π) (g.mono fun a m => by simp [show π a = 0 from kπ.ge m]) X fun a u => cm a (eX a ▸ u.map σ)
  have e := h.lift_ext (ls.map σ) (s' := y) ⟨ly, l₁.trans ky.ge, by rw [← eφ, ← ei]; rfl⟩ fun a => by simp [es, eX]
  have t (a) : s (plainToLadder O D n a) = i (π a) := DFunLike.congr_fun ls.eq a
  have z : JetLifting.lifts S 𝔞 ≤ RingHom.ker s := JetLifting.lifts_le.2 ⟨ls.le, fun a m => by simp [t, show π a = 0 from kπ.ge m]⟩
  obtain ⟨u, a, b⟩ := fl (s v) (π r) (by simpa [t] using z m) fun z => hv (ky.le (by rw [← e]; exact z))
  obtain ⟨u, rfl⟩ := su u
  exact Ideal.subset_span ⟨u, fun m => b ((DFunLike.congr_fun eφ u).trans (ky.ge m)), kπ.le (by simpa using a)⟩

theorem std_blk : (RankInduction₂.blk D b).Std n b := ⟨fun _ _ _ => rfl, nofun⟩
theorem std_nil : ({} : Cond D.K).Std n (n + 1) := ⟨fun _ _ _ => (if_neg (by omega)).symm, nofun⟩

theorem blk_le {R : Type} [CommRing R] [Algebra O R] {P : Loc D.K n R} {I} (l : Cond.ideal O {} P ≤ I)
    (h : ∀ (v : WildPrime D.K) (g : Dec v.1) (i : Fin (n + 1)) h, (RankInduction₂.blk D b).wt v i = some h → g.1.1 ∈ v.1.place.I → P.δ v g i - epow O g.1 h ∈ I) :
    (RankInduction₂.blk D b).ideal O P ≤ I := Ideal.span_le.2 fun r e => by
  cases e with
  | w => exact l (Ideal.subset_span .w)
  | tri v g i k o => exact l (Ideal.subset_span (.tri v g i k o))
  | chr v g i => exact l (Ideal.subset_span (.chr v g i))
  | tors v g j o => exact l (Ideal.subset_span (.tors v g j o))
  | wt v g i k a c => exact h v g i k a c
  | cut _ _ _ _ o => exact o.choose_spec.1.elim
  | zero _ o | half _ _ _ _ o | tie _ _ _ _ o | modp _ o => exact False.elim o

theorem nil_le : Cond.ideal O {} (uS O D.K n).toLoc ≤ 𝔠.ideal O (uS O D.K n).toLoc := le_sup_right.trans (JetLifting.f_ideal JetLifting.map_plainToLadder).le
theorem locus_nil : (RankInduction₂.blk D (n + 1)).locus 𝔶 S = Cond.locus {} 𝔶 S :=
  locus_congr (le_antisymm (blk_le le_rfl fun _ _ i _ e => by have := (FlaggedLoci.blk_wt.1 e).1; omega) nil_le)

variable (U : IsUnobstructed₃ 𝔶 S)
include U

theorem sheet_le : Cond.locus {} 𝔶 S ≤ (RankInduction₂.blk D b).locus 𝔶 S := locus_mono nil_le le_rfl U U std_nil.valid (U.at_of_std std_blk)
theorem parallelIdeal_le_comap_locus (s : 𝔠.Std n b) : conditionSolutionIdeal O 0 D.K.G 𝔠 S ≤ (𝔠.locus 𝔶 S).comap (plainToLadder O D n) :=
  (JetLifting.pall_le_comap_sup_ideal JetLifting.map_plainToLadder plainSolutionIdeal_plainToLadder).trans (Ideal.comap_mono (U.nice (U.at_of_std s)).ge)
theorem good_sheet {𝔞} (l : (Cond.locus {} 𝔶 S).comap (plainToLadder O D n) ≤ 𝔞) : JetLifting.Good S 𝔞 :=
  ⟨_, l, (U.nice (U.at_of_std std_nil)).prime.comap _, parallelIdeal_le_comap_locus U std_nil, fun j m => (U.t_mem (U.at_of_std std_nil) j).1 (by rwa [← JetLifting.f_t JetLifting.map_plainToLadder])⟩

theorem inner : RankInduction₂.Inner (Cond.locus {} 𝔶 S) ((RankInduction₂.blk D b).locus 𝔶 S) 𝔶 := by
  have a := U.at_of_std (std_blk (b := b))
  refine ⟨{ U.nice a with ge := sheet_le U }, (U.p_mem a).1, fun j => (U.t_mem a j).1, fun v i k lt h => ?_⟩
  obtain ⟨u, ne, s⟩ := U.spansAt a std_blk (v := v) rfl id
  have c (g i) := (U.nice a).ge (Ideal.mem_sup_right (Ideal.subset_span (.chr v g i)))
  generalize (RankInduction₂.blk D b).locus 𝔶 S = Y at *
  let ℓ : Mat n (𝒰 O D.K n) →ₗ[𝒰 O D.K n] 𝒰 O D.K n := Matrix.entryLinearMap _ _ i i - Matrix.entryLinearMap _ _ k k
  suffices u • .single i i 1 ∈ Submodule.comap ℓ Y from (ne (by simpa [ℓ, lt.ne] using this)).elim
  refine SetLike.le_def.1 ?_ (s (.single i i 1) fun a b o => Matrix.single_apply_of_ne _ _ _ _ _ (by rintro ⟨rfl, rfl⟩; simp [Out] at o))
  refine sup_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun g => ?_)) (Submodule.smul_le.2 fun r m y _ => ?_)
  · simpa [ℓ] using sub_mem (add_mem (c g i) (h g)) (c g k)
  · rw [Submodule.mem_comap, map_smul]; exact Y.mul_mem_right _ m

end ArtinAllFields.EF.Rat.JetComparison
