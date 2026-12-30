import Gln.GaussianModel.FormsAsCovers.Sheaf.Fibre.FrameLimits

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Bands
open CategoryTheory Limits Filter Topology RamanujanBound FormsAsCovers.Sheaf FormsAsCovers.Sheaf.Fibre
open NullSerreQuotient (Q)

variable {C K : Type*} [Category C] [Abelian C] [Category K] [Abelian K] [SemiLength K] {ε : ℝ}

section
variable [SemiLength C] {S : Type*} {E : K ⥤ C} (act : S → (E ⟶ E))

def Generic : Prop := ∀ {ι : Type} [Countable ι] {A : ι → K} {X Y : ι → C} (u : ∀ k, X k ⟶ E.obj (A k)) (v : ∀ k, E.obj (A k) ⟶ Y k) (f : ι → S),
  ∃ g, ∀ k, rank (u k ≫ (act (f k)).app _ ≫ v k) ≤ 2 * rank (u k ≫ (act g).app _ ≫ v k)

def Closed : Prop := ∀ {A : K} {Y : C} (j : Y ⟶ E.obj A) {θ : ℝ}, (∀ f, exc j (j ≫ (act f).app A) ≤ θ) →
  ∃ (A' : K) (a : A ⟶ A'), rank (j ≫ E.map a) ≤ θ ∧ len (E.obj A) ≤ rank (E.map a) + rank j + θ

theorem eventually_rank (z : Fibre.CharZero C) {X Y : C} (f g : X ⟶ Y) (pos : 0 < ε) : ∀ᶠ c : ℤ in cofinite, rank f ≤ rank (c • f + g) + ε := by
  by_contra h
  obtain ⟨n, l⟩ := exists_lt_nsmul pos (rank f)
  obtain ⟨s, sub, rfl⟩ := Set.Infinite.exists_subset_card_eq h n
  exact (l.trans_le (Finset.card_nsmul_le_sum _ _ _ fun c m => by linarith [not_le.1 (show ¬rank f ≤ rank (c • f + g) + ε from sub m)])).not_ge (sum_drop_le z s f g)

theorem exists_generic (z : Fibre.CharZero C) [AddCommGroup S] {ι : Type*} {X Y : ι → C} (φ : ∀ k, S →+ (X k ⟶ Y k)) (f : ι → S) (s : Finset ι)
    (pos : 0 < ε) : ∃ g, ∀ k ∈ s, rank (φ k (f k)) ≤ 2 * rank (φ k g) + ε := by
  induction s using Finset.cons_induction generalizing ε with
  | empty => exact ⟨0, by simp⟩
  | cons i s n ih =>
    obtain ⟨g, h⟩ := ih (half_pos pos)
    obtain ⟨c, l⟩ := ((s.cons i n).eventually_all.2 fun k _ => eventually_rank z (φ k g) (φ k (f i)) (ε := ε / 4) (by positivity)).exists
    refine ⟨c • g + f i, fun k m => ?_⟩
    rw [map_add, map_zsmul]
    obtain rfl | o := Finset.mem_cons.1 m
    · have := rank_sub_le (c • φ k g + φ k (f k)) (c • φ k g)
      rw [add_sub_cancel_left] at this; linarith [l k m, rank_smul_le c (φ k g)]
    · linarith [l k m, h k o]

theorem exists_ends {A : C} {X Y : NullSerreQuotient C} (u : X ⟶ (Q C).obj A) (v : (Q C).obj A ⟶ Y) :
    ∃ (X' Y' : C) (u' : X' ⟶ A) (v' : A ⟶ Y'), ∀ f : A ⟶ A, rank (u ≫ (Q C).map f ≫ v) = rank (u' ≫ f ≫ v') := by
  obtain ⟨X, rfl⟩ := NullSerreQuotient.obj_surjective X
  obtain ⟨Y, rfl⟩ := NullSerreQuotient.obj_surjective Y
  obtain ⟨X', u', s, _, a⟩ := NullSerreQuotient.exists_rightFraction u
  obtain ⟨Y', v', t, _, b⟩ := NullSerreQuotient.exists_leftFraction v
  refine ⟨X', Y', u', v', fun f => ?_⟩
  rw [← NullSerreQuotient.rank_map (u' ≫ _), Functor.map_comp, Functor.map_comp, ← a, ← b, ← rank_comp_mono _ ((Q C).map t), ← rank_epi_comp ((Q C).map s)]
  simp only [Category.assoc]

theorem exists_mono {A : C} {Y : NullSerreQuotient C} (j : Y ⟶ (Q C).obj A) : ∃ (Z : C) (i : Z ⟶ A), Mono i ∧
    (∀ {A' θ} (a : A ⟶ A'), rank (i ≫ a) ≤ θ → len A ≤ rank a + rank i + θ →
      rank (j ≫ (Q C).map a) ≤ θ ∧ len ((Q C).obj A) ≤ rank ((Q C).map a) + rank j + θ) ∧
    ∀ f, exc ((Q C).map i) ((Q C).map i ≫ f) ≤ exc j (j ≫ f) := by
  obtain ⟨Z, i, m, e, w⟩ := NullSerreQuotient.exists_subobject (image.ι j)
  obtain ⟨p, _, rfl⟩ : ∃ p : Y ⟶ _, Epi p ∧ p ≫ (Q C).map i = j := ⟨factorThruImage j ≫ e.hom, inferInstance, by rw [Category.assoc, w, image.fac]⟩
  refine ⟨Z, i, m, fun a x y => ?_, fun f => ?_⟩
  · rw [Category.assoc, rank_epi_comp, rank_epi_comp p, ← Functor.map_comp, NullSerreQuotient.rank_map, NullSerreQuotient.rank_map, NullSerreQuotient.rank_map]; exact ⟨x, y⟩
  have a := rank_comp_le_exc_add_rank_comp (p ≫ (Q C).map i) ((p ≫ (Q C).map i) ≫ f) (cokernel.π ((Q C).map i))
  rw [Category.assoc p _ (cokernel.π _), cokernel.condition, comp_zero, RamanujanBound.rank_zero, add_zero] at a
  exact .trans (by simp only [exc, Category.assoc, rank_epi_comp p, le_refl]) a

end

variable {P : Type*} [Category P] [Preadditive P] [HasFiniteBiproducts P] [Length C] {L : Line P} {W : P ⥤ C} [W.Additive] (B : Band L W) (thick : L.Thick W)

omit [Length C] [W.Additive] in
theorem times_add (f g A) : B.times (f + g) A = B.times f A + B.times g A := by
  rw [← NatTrans.app_add, ← liftNat_add, Band.times]
  congr 2; ext; simp [Band.ratio]

include thick

theorem generic : Generic (B.act (hyperfilter ℕ)) := fun {ι} _ A X Y u v f => by
  classical
  choose X' Y' u' v' e using fun k => exists_ends (A := B.terms (A k).out) (u k) (v k)
  obtain ⟨s, late⟩ := exists_seq_tendsto (atTop : Filter (Finset ι))
  choose g h using fun n : ℕ => exists_generic thick.charZero
    (fun k => .mk' (fun f => (u' k).hom n ≫ B.times f ((A k).out.obj n) ≫ (v' k).hom n) fun _ _ => by rw [times_add]; simp) (f · n) (s n)
    (Nat.one_div_pos_of_nat (n := n))
  have lim (k) (g : ℕ → L.S) : Tendsto (fun n => rank ((u' k).hom n ≫ B.times (g n) ((A k).out.obj n) ≫ (v' k).hom n)) (hyperfilter ℕ)
      (𝓝 (rank (u k ≫ (B.act _ g).app ((Q _).obj (A k).out) ≫ v k))) := by
    rw [Values.evalNat_app, e]; exact BddFamily.tendsto_rank _
  refine ⟨g, fun k => (le_of_tendsto_of_tendsto (lim k (f k)) (((lim k g).const_mul 2).add
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)) ?_).trans_eq (add_zero _)⟩
  exact Nat.hyperfilter_le_atTop ((late.eventually_ge_atTop {k}).mono fun n m => h n k (by simpa using m))

theorem closed_family (wide : ∀ V, Epi (B.π.app (L.τ.obj V))) {X} {Z : BddFamily (hyperfilter ℕ) fun _ => C} (i : Z ⟶ B.terms X) [Mono i] {θ : ℝ} {t : ℕ → ℝ}
    (lim : Tendsto t (hyperfilter ℕ) (𝓝 θ)) (le : ∀ n f, exc (i.hom n) (i.hom n ≫ B.times f (X.obj n)) ≤ t n) : ∃ (X' : _) (a : X ⟶ X'),
      rank (i ≫ Atlas.termsHom a) ≤ θ ∧ len (B.terms X) ≤ rank (Atlas.termsHom a) + rank i + θ := by
  have : ∀ n, Mono (i.hom n) := fun n => (BddFamily.eval (hyperfilter ℕ) (fun _ => C) n).map_mono i
  choose A' a epi x y using fun n : ℕ => B.exists_near_kernel thick (A := X.obj n) (i.hom n) wide (le n) (Nat.one_div_pos_of_nat (n := n))
  let X' : BddFamily (hyperfilter ℕ) fun _ => Formulas B.T :=
    ⟨A', X.2.imp fun _ h => h.mono fun n => (len_le_of_epi ((Formula.lift B.T).map (a n))).trans⟩
  let b : X ⟶ X' := BddFamily.homMk a
  have zero := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  rw [rank_of_mono i]
  exact ⟨X', b, (le_of_tendsto_of_tendsto' (BddFamily.tendsto_rank (i ≫ Atlas.termsHom b)) (lim.add (zero.const_mul 2)) x).trans (by simp),
    (le_of_tendsto_of_tendsto' (B.terms X).tendsto_len (((BddFamily.tendsto_rank (Atlas.termsHom b)).add Z.tendsto_len).add (lim.add zero)) y).trans (by simp)⟩

theorem closed (wide : ∀ V, Epi (B.π.app (L.τ.obj V))) : Closed (B.act (hyperfilter ℕ)) := fun {A Y} j θ h => by
  obtain ⟨X, rfl⟩ := NullSerreQuotient.obj_surjective A
  obtain ⟨Z, i, _, same, keeps⟩ := exists_mono (A := B.terms X) j
  obtain ⟨t, lim, le⟩ := B.exists_uniform (θ := θ) i i fun f => (keeps _).trans (h f)
  obtain ⟨X', a, x, y⟩ := closed_family B thick wide i lim le
  refine ⟨(Q _).obj X', (Q _).map a, ?_⟩
  rw [← Atlas.eval_map a]
  exact same (Atlas.termsHom a) x y

end FormsAsCovers.GenericFibreTheory.Bands
