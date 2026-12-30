import Gln.GaussianModel.FormsAsCovers.GenericFibre.Band.Generic
import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.DenseFunctorLimits
import Gln.GaussianModel.FormsAsCovers.ShearedStability.GoodSheaves.AdditiveBounds

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Bands
open CategoryTheory Limits Filter Topology RamanujanBound Rational FormsAsCovers.Sheaf.Fibre
open NullSerreQuotient (Q)
open scoped NNReal

variable {C C' K S : Type*} [Category C] [Abelian C] [SemiLength C] [Category C'] [Abelian C'] [SemiLength C'] [Category K] [Abelian K] [SemiLength K]
  {E : K ⥤ C} [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] [Scales E 1] {act : S → (E ⟶ E)} {w : ℕ → ℝ≥0} {μ θ : ℝ}

variable (K w) in
abbrev Family := BddFamily (hyperfilter ℕ) fun i => Scaled (w i) K

def seqNat (ν : ℕ → (E ⟶ E)) : terms E (hyperfilter ℕ) w ⟶ terms E (hyperfilter ℕ) w :=
  ⟨fun X => BddFamily.homMk fun i => (ν i).app (X.obj i), fun _ _ f => BddFamily.hom_ext fun i => (ν i).naturality (f.hom i)⟩

theorem tendsto_scaled {X Y : Family C w} (f : X ⟶ Y) :
    Tendsto (fun i => w i * rank ((ofScaled C (w i)).map (f.hom i))) (hyperfilter ℕ) (𝓝 (rank f)) := (BddFamily.tendsto_rank f).congr fun _ => rank_scaled ..

theorem Generic.limit (h : Generic act) {A : Family K w} {X Y : ℕ → Limit C (hyperfilter ℕ) w} (u : ∀ l, X l ⟶ (Q _).obj ((terms E _ w).obj A))
    (v : ∀ l, (Q _).obj ((terms E _ w).obj A) ⟶ Y l) (f : ℕ → ℕ → S) : ∃ g, ∀ l,
      rank (u l ≫ (Q _).map ((seqNat fun i => act (f l i)).app A) ≫ v l) ≤ 2 * rank (u l ≫ (Q _).map ((seqNat fun _ => act g).app A) ≫ v l) := by
  choose X' Y' u' v' e using fun l => exists_ends (u l) (v l)
  obtain ⟨g, k⟩ := h (ι := ℕ × ℕ) (A := fun k => A.obj k.2) (fun k => (ofScaled C _).map ((u' k.1).hom k.2))
    (fun k => (ofScaled C _).map ((v' k.1).hom k.2)) fun k => f k.1 k.2
  refine ⟨g, fun l => ?_⟩
  rw [e, e]
  exact le_of_tendsto_of_tendsto' (tendsto_scaled _) ((tendsto_scaled _).const_mul 2) fun i =>
    (mul_le_mul_of_nonneg_left (k (l, i)) (w i).2).trans_eq (mul_left_comm ..)

theorem excess_kernel {X Y Z : C} (q : Y ⟶ Z) (h : X ⟶ Y) : exc (kernel.ι q) h = rank (h ≫ q) := by
  rw [exc, ← rank_comp_mono _ (Abelian.factorThruCoimage q)]; simp

theorem exists_half [Nonempty S] {r : S → ℝ} (p : ∀ f, 0 ≤ r f) (h : ∀ f, r f ≤ θ) : ∃ f, ∀ g, r g ≤ 2 * r f := by
  by_cases! z : ∀ g, r g ≤ 0
  · exact ‹Nonempty S›.elim fun f => ⟨f, fun g => by linarith [z g, p f]⟩
  obtain ⟨a, z⟩ := z
  exact (exists_near_max r h (half_pos z)).imp fun f k g => by linarith [k a, k g]

variable (T : C ⥤ C') [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] [Scales T 1] (p : E ⋙ T ⟶ E ⋙ T)

def farNat : terms E (hyperfilter ℕ) w ⋙ terms T _ w ⟶ terms E (hyperfilter ℕ) w ⋙ terms T _ w :=
  ⟨fun X => BddFamily.homMk fun i => p.app (X.obj i), fun _ _ f => BddFamily.hom_ext fun i => p.naturality (f.hom i)⟩

variable {T p} (closed : Closed act) (hp : ∀ A, rank (p.app A) ≤ μ * len A) (hμ : μ ∈ Set.Icc 0 1)
include closed hp hμ

theorem Closed.rank_le {A : K} {N : C} (q : E.obj A ⟶ N) (h : ∀ f, rank (kernel.ι q ≫ (act f).app A ≫ q) ≤ θ) :
    rank (p.app A ≫ T.map q) ≤ μ * rank q + 3 * θ := by
  obtain ⟨A', a, x, y⟩ := closed (kernel.ι q) (θ := θ) fun f => by simpa [excess_kernel] using h f
  have g := Shear.Good.rank_ghost (f := T.map (kernel.ι (E.map a))) (g := T.map (E.map a))
    (fun t z => @ShortComplex.Exact.lift' _ _ _ _ _ ((ShortComplex.exact_kernel (E.map a)).map T) _ t z (T.map_mono (kernel.ι _))) (p.app A) (T.map q)
  have c := rank_add_exc_comm (kernel.ι q) (kernel.ι (E.map a))
  have s : rank (p.app A ≫ T.map (E.map a)) ≤ μ * rank (E.map a) := by
    rw [rank_map E, one_mul]
    refine .trans ?_ (hp (image a))
    refine .trans (le_of_eq (congrArg _ ?_)) (rank_comp_comp_le ((E ⋙ T).map (factorThruImage a)) _ ((E ⋙ T).map (image.ι a)))
    rw [p.naturality_assoc, ← Functor.map_comp, image.fac]; rfl
  rw [← T.map_comp, rank_map T] at g
  simp only [excess_kernel, rank_ι] at c y
  have : rank (E.map a) ≤ rank q + θ := by linarith [rank_sylvester (kernel.ι q) (E.map a), rank_ι q]
  linarith [mul_le_mul_of_nonneg_left this hμ.1, mul_le_mul_of_nonneg_right hμ.2 ((rank_nonneg _).trans x)]

theorem Closed.rank_limit [Nonempty S] (gen : Generic act) {A : Family K w} {N} (q : (Q _).obj ((terms E _ w).obj A) ⟶ N)
    (h : ∀ g, ∃ c, q ≫ c = (Q _).map ((seqNat fun _ => act g).app A) ≫ q) :
    rank ((Q _).map ((farNat T p).app A) ≫ (Limit.map T _ w).map q) ≤ μ * rank q := by
  obtain ⟨N, rfl⟩ := NullSerreQuotient.obj_surjective N
  obtain ⟨Z, v, s, _, e⟩ := NullSerreQuotient.exists_leftFraction q
  let q' (i) : E.obj (A.obj i) ⟶ _ := (ofScaled C (w i)).map (v.hom i)
  let j : (⟨fun i => kernel (q' i), ((terms E _ w).obj A).2.imp fun _ h => h.mono fun i =>
    (mul_le_mul_of_nonneg_left (len_le_of_mono (kernel.ι (q' i))) (w i).2).trans⟩ : Family C w) ⟶ (terms E _ w).obj A := BddFamily.homMk fun i => kernel.ι (q' i)
  choose f max using fun i => exists_half (r := fun f => rank (kernel.ι (q' i) ≫ (act f).app _ ≫ q' i)) (fun _ => rank_nonneg _) fun _ => rank_le_src _
  obtain ⟨g, k⟩ := gen.limit (fun _ => (Q _).map j) (fun _ => (Q _).map v) fun _ => f
  obtain ⟨c, h⟩ := h g
  have z : (Q _).map j ≫ q = 0 := zero_of_comp_mono ((Q _).map s) <| by
    rw [Category.assoc, e, ← Functor.map_comp, show j ≫ v = 0 from BddFamily.hom_ext fun i => kernel.condition (q' i), Functor.map_zero]
  replace k := (k 0).trans_eq (show _ = 0 by rw [← e, ← reassoc_of% h, reassoc_of% z]; simp)
  rw [← Functor.map_comp, ← Functor.map_comp, NullSerreQuotient.rank_map] at k
  rw [← rank_comp_mono _ ((Limit.map T _ w).map ((Q _).map s)), ← rank_comp_mono q ((Q _).map s), Category.assoc, ← Functor.map_comp, e, NullSerreQuotient.rank_map]
  refine (congrArg rank ((Q _).map_comp _ ((terms T _ w).map v))).ge.trans ((NullSerreQuotient.rank_map _).le.trans ?_)
  refine (le_of_tendsto_of_tendsto' (tendsto_scaled _) (((tendsto_scaled v).const_mul μ).add
    ((tendsto_scaled (j ≫ (seqNat fun i => act (f i)).app A ≫ v)).const_mul 6)) fun i => ?_).trans (by linarith)
  refine (mul_le_mul_of_nonneg_left (closed.rank_le hp hμ (q' i) (max i)) (w i).2).trans_eq ?_
  exact (fun a b c : ℝ => show a * (μ * b + 3 * (2 * c)) = μ * (a * b) + 6 * (a * c) by ring) (w i) _ _

end FormsAsCovers.GenericFibreTheory.Bands
