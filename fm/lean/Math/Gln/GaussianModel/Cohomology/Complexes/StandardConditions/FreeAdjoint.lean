import Gln.GaussianModel.Ramanujan.Module.Free.FiniteResolution
import Gln.GaussianModel.Ramanujan.Stability.RoughCuts.Main

noncomputable section
namespace GaussianCohomology.Cut.Conditions
open CategoryTheory Limits Function RamanujanBound RamanujanBound.Free RamanujanBound.Variety RamanujanBound.Variety.Mod RamanujanBound.RegularLocal

section
variable {k σ : Type} [Field k] [Fintype σ] [Nonempty σ]

theorem reach_step (V : (space k σ).Mod) (g : ℕ) (h : ∀ n : ℤ, g ≤ n → V.Good n) : ∃ (ι : Type) (d : ι → ℤ) (f : (space k σ).free d ⟶ V),
    (∀ i, |d i| ≤ (g + Fintype.card σ : ℕ)) ∧ (∀ n : ℤ, 0 ≤ n → ∀ m ∈ V.deg n, m ∈ f.hom.range) ∧ (space k σ).Null (V ⧸ f.hom.range) ∧
      (∀ n : ℤ, (g + Fintype.card σ : ℕ) ≤ n → (ker f).Good n) ∧ ∀ n : ℤ, n < 0 → ∀ m ∈ (ker f).deg n, m = 0 := by
  have reg : V.Regular (Free.coordinates k σ).deg (g : ℤ) := fun n => h (g + n • (1 : ℤ)) (by simp)
  let b : ℤ := g + Fintype.card σ
  let I : Set ℤ := .Icc 0 b
  have le : V.spanDeg {(g + Fintype.card σ • (1 : ℤ) : ℤ)} ≤ (cover V I).hom.range :=
    (spanDeg_mono (Set.singleton_subset_iff.2 (show g + Fintype.card σ • (1 : ℤ) ∈ I by simp [I, b]; omega))).trans le_range_cover
  have onto (n : ℤ) (l : 0 ≤ n) (m) (hm : m ∈ V.deg n) : m ∈ (cover V I).hom.range := by
    obtain c | c := le_total n b
    · exact le_range_cover (mem_spanDeg hm ⟨l, c⟩)
    · exact le (reg.mem_spanDeg (n := (n - g).toNat) (Nat.le_succ _) (by omega)
        (V.mem_of_eq hm (show n = g + (n - g).toNat • (1 : ℤ) by simp; omega)))
  have null := (reg.null_quot ample_one (Nat.le_succ _)).of_surjective _ (Submodule.factor_surjective le)
  refine ⟨_, _, cover V I, ?_, onto, null, fun n l => good_ker _ null (good_free.2 ?_) (h n (by omega)) (onto n (by omega)), fun n l m hm => ?_⟩
  · rintro ⟨⟨c : ℤ, _ : 0 ≤ c, _ : c ≤ b⟩, _⟩
    exact show |-c| ≤ _ from abs_le.2 (by omega)
  · rintro ⟨⟨c : ℤ, -, e : c ≤ b⟩, _⟩
    exact space_good k σ (show _ < n + -c by have := Nat.card_pos (α := σ); omega)
  · exact Subtype.ext (Finsupp.ext fun i => space_deg_neg (Int.sub_neg_of_lt (l.trans_le i.1.2.1))
      (by have := (Submodule.mem_iInf _).1 (show m.1 ∈ ((space k σ).free _).deg n from hm) i; exact this))

theorem reach_uniform (V : (space k σ).Mod) (g : ℕ) (h : ∀ n : ℤ, g ≤ n → ∀ i, (V.H (i + 1)).deg n = ⊥) :
    Reach (X := space k σ) {n : ℤ | |n| ≤ (g + (Nat.card σ + 2) * Fintype.card σ : ℕ)} V := by
  generalize e : g + (Nat.card σ + 2) * Fintype.card σ = M
  have key (p : ℕ) (V : (space k σ).Mod) (g : ℕ) (h : ∀ n : ℤ, g ≤ n → V.Good n) (z : ∀ n : ℤ, n < 0 → ∀ m ∈ V.deg n, m = 0) (pd : ProjectiveDimensionAtMost (space k σ).A V p)
      (l : g + (p + 1) * Fintype.card σ ≤ M) : Reach (X := space k σ) {n : ℤ | |n| ≤ M} V := by
    induction p generalizing V g
    all_goals
      obtain ⟨ι, d, f, hd, o, n, h', z'⟩ := reach_step V g h
      replace hd i : |d i| ≤ M := (hd i).trans (Int.ofNat_le.2 (by nlinarith))
      replace o := (surjective_iff f).2 fun (g : ℤ) m hm => (le_or_gt 0 g).elim (o g · m hm) fun l => ⟨0, by simp [z g l m hm]⟩
    case zero =>
      have := projectiveDimensionAtMost_zero_iff.1 pd
      exact fun P c u => c.retract (retractOfProjective f o) (u ι d hd)
    case succ p ih => exact .of_ker hd n (ih _ _ h' z' ((projectiveDimensionAtMost_succ_iff (Short.ker o).inj (Short.ker o).exact o).1 pd) (by linarith))
  obtain ⟨ι, d, f, hd, -, n, h', z⟩ := reach_step (V.H 0) g fun n l => good_H.2 (h n l)
  exact .of_iso V.toH (null_ker_toH _ V) (null_coker_toH _ V)
    (.of_ker (fun i => (hd i).trans (Int.ofNat_le.2 (by nlinarith))) n (key _ _ _ h' z (hasProjectiveDimensionLE_mvPolynomial k σ _) (by linarith)))

end

def isColimitFree {k : Type} [CommRing k] {X : Variety k} {ι : Type} (d : ι → X.G) :
    Σ i : ∀ a, X.O.twist (d a) ⟶ X.free d, IsColimit (Cofan.mk _ i) := by
  classical
  have ex {M : X.Mod} (u : ∀ a, X.O.twist (d a) ⟶ M) : ∃ v : X.free d ⟶ M, ∀ a, v.hom ∘ₗ Finsupp.lsingle a = (u a).hom :=
    let w a : X.A →ₗ[X.A] M := (u a).hom
    ⟨⟨Finsupp.lsum ℕ w, fun h => Submodule.sum_mem _ fun a _ => (u a).map_mem ((Submodule.mem_iInf _).1 h a)⟩, Finsupp.lsum_comp_lsingle ℕ w⟩
  choose v hv using @ex
  refine ⟨fun a => ⟨Finsupp.lsingle a, fun h => (Submodule.mem_iInf _).2 fun b => ?_⟩, Cofan.IsColimit.mk _ (fun s => v s.inj)
    (fun s a => hom_injective (hv s.inj a)) fun s m e => hom_injective (Finsupp.lhom_ext' fun a => by rw [hv]; exact congrArg Variety.Mod.Hom.hom (e a))⟩
  obtain rfl | n := eq_or_ne a b
  · simpa using h
  · simp [n]

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {M : Type*} [Category M] [Preadditive M] [HasZeroObject M] [HasShift M ℤ] [∀ n : ℤ, (shiftFunctor M n).Additive] [Pretriangulated M]
  [IsTriangulated D] [HasCoproducts.{0} D] [HasProductsOfShape ℕ D] [IsTriangulated M] [HasCoproducts.{0} M] [Sized D]
  {σ : Stability (FinPart D)} {U : M ⥤ D} [U.CommShift ℤ] [U.IsTriangulated] [∀ ι : Type, PreservesColimitsOfShape (Discrete ι) U] {ε : ℝ}

theorem hasFree_of_fin (n : 0 ≤ ε) (l : ε ≤ 1) (h : ∀ θ B, σ.below θ B → ∃ (A : M) (η : B.obj ⟶ U.obj A),
    (∀ F, Bijective fun u : A ⟶ F => η ≫ U.map u) ∧ σ.Lower (θ + ε) (U.obj A)) : HasFree σ U ε := by
  refine ⟨n, l, fun {θ Y N} y low => ?_⟩
  induction low generalizing N with
  | of b =>
    obtain ⟨B, b, rfl⟩ := b
    obtain ⟨A, η, u, low⟩ := h θ B b
    obtain ⟨a, e⟩ := (u N).2 y
    exact ⟨A, a, η, ⟨low, fun p _ => (u _).1 ((p B b _).trans (p B b _).symm)⟩, e⟩
  | ext s _ _ first second =>
    obtain ⟨u, g, s⟩ := s
    obtain ⟨A, a, v, l, e⟩ := first (u ≫ y)
    obtain ⟨Q, q, t⟩ := IsTri.cone a
    obtain ⟨w, hw⟩ := s.desc (y ≫ U.map q) (by rw [← reassoc_of% e, (t.map U).zero, comp_zero])
    obtain ⟨F, f, w, l', rfl⟩ := second w
    obtain ⟨Q', q', t'⟩ := IsTri.cone f
    obtain ⟨A', a', t''⟩ := IsTri.cocone (q ≫ q')
    obtain ⟨_, _, o, -⟩ := t.octahedral_cocone t' t''
    obtain ⟨v, e⟩ := (t''.map U).lift y (by simp [← reassoc_of% hw, (t'.map U).zero])
    exact ⟨A', a', v, .ext o.isExt l l', e⟩
  | shift _ ih =>
    obtain ⟨N', ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (shiftFunctor M (1 : ℤ)) N
    let i A : U.obj (A⟦(1 : ℤ)⟧) ≅ (U.obj A)⟦(1 : ℤ)⟧ := (U.commShiftIso (1 : ℤ)).app A
    obtain ⟨y', w⟩ := (shiftFunctor D (1 : ℤ)).map_surjective (y ≫ U.map e.inv ≫ (i N').hom)
    obtain ⟨A, a, v, l, rfl⟩ := ih y'
    have c : U.map (a⟦(1 : ℤ)⟧') = (i A).hom ≫ (U.map a)⟦(1 : ℤ)⟧' ≫ (i N').inv := (NatIso.naturality_2 (U.commShiftIso (1 : ℤ)) a).symm
    rw [Functor.map_comp] at w
    exact ⟨_, a⟦(1 : ℤ)⟧' ≫ e.hom, v⟦(1 : ℤ)⟧' ≫ (i A).inv, .shift ⟨l.lower.mono, fun k => l.perp k.mono⟩, by simp [c, reassoc_of% w]⟩
  | sum i c _ ih =>
    choose A a v l e using fun j => ih j (i j ≫ y)
    obtain ⟨w, h⟩ : ∃ w, ∀ j, i j ≫ w = v j ≫ U.map (Sigma.ι A j) := ⟨_, Cofan.IsColimit.fac c _⟩
    exact ⟨_, Sigma.desc a, w, .sigma l, Cofan.IsColimit.hom_ext c _ _ fun j => show i j ≫ _ = i j ≫ _ by simp [reassoc_of% h, ← U.map_comp, e]⟩

end GaussianCohomology.Cut.Conditions
