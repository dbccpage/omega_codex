import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Riesz.TopDegree
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Slope.FiniteSlope
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexRank
noncomputable section
namespace ArtinAllFields.EF.An.RieszTheory
open CategoryTheory Limits CochainComplex HomologicalComplex Sh
open ArtinAllFields.OperatorCalculus (Htpy RankAt)
variable {B A Q G H ι : Type} [CommRing B] [CommRing A] [CommRing Q] [Group G] [Group H] [TopologicalSpace H] {κ : Type 1}

theorem map_iter {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (F : 𝒞 ⥤ 𝒟) {V : 𝒞} (w : V ⟶ V) (n : ℕ) : F.map ((w ≫ ·)^[n] (𝟙 V)) = (F.map w ≫ ·)^[n] (𝟙 _) := by
  induction n with
  | zero => exact F.map_id V
  | succ n ih => simp only [Function.iterate_succ_apply', F.map_comp, ih]

theorem hm_iterate_comp_eq_pow {Y : ArtinAllFields.OperatorCalculus.Cx Q} (w : Y ⟶ Y) (n : ℕ) (d) : hm ((w ≫ ·)^[n] (𝟙 Y)) d = hm w d ^ n := by
  induction n with
  | zero => exact congr($(homologyMap_id Y d).hom)
  | succ n ih => rw [pow_succ, ← ih, Function.iterate_succ_apply', hm, homologyMap_comp]; rfl

section
variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasBinaryBiproducts 𝒞] {Z : Kos ι 𝒞} {b : ℕ} {x : B →+* A} (Φ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx B) [Φ.Additive]

theorem within_cones (h : Within b Z.C) : ∀ l : List ι, Within (b + l.length) ((Kos.cones l).obj Z).C
  | [] => h
  | _ :: l => fun i (lt : b + (l.length + 1) < _) => (mappingCone.isZero_X_iff _ i).2 ⟨within_cones h l _ (by omega), within_cones h l _ (by omega)⟩

theorem rank_cones (f : Z ⟶ Z) {j r} (h : ∀ a, RankAt x (Φ.map (f.1.f a)) j r) (l : List ι) : ∀ a, RankAt x (Φ.map (((Kos.cones l).map f).1.f a)) j (r * 2 ^ l.length) := by
  have key {C : CochainComplex 𝒞 ℤ} {u f : C ⟶ C} (e) {r} (h : ∀ a, RankAt x (Φ.map (f.f a)) j r) (a) : RankAt x (Φ.map ((mappingCone.map u u f f e).f a)) j (r + r) := by
    rw [← Category.comp_id ((mappingCone.map u u f f e).f a), ← mappingCone.id_X u a _ rfl, Preadditive.comp_add, PatchedBaseChange.map_fst_assoc, PatchedBaseChange.map_snd_assoc]
    simp only [Φ.map_add, Φ.map_comp]
    exact (((h _).postcomp _).precomp _).add (((h _).postcomp _).precomp _)
  induction l with
  | nil => rw [List.length_nil, pow_zero, mul_one]; exact h
  | cons k l ih => rw [List.length_cons, pow_succ, ← mul_assoc, mul_two]; exact key (((Kos.cones l).map f).2 k) ih

theorem rank_kos [Fintype ι] (f : Z ⟶ Z) (z : Within b Z.C) (g : ℤ → ℕ) (h : ∀ j a, RankAt x (Φ.map (f.1.f a)) j (g j)) {m} (e : (Finset.univ (α := ι)).toList.length = m) (t) :
    RankAt x (((tot Φ).map (kos.map f) ≫ ·)^[2 * (b + m) + 1] (𝟙 _)) t ((2 * (b + m) + 1) * (Finset.Icc (-(b + m : ℤ)) (b + m)).sup fun a => g (t - a) * 2 ^ m) := by
  rw [← map_iter]
  refine Tot.rank_within Φ (V := kos.obj Z) (e ▸ within_cones z _) _ fun a l => (rank_cones Φ f (h (t - a)) _ a).mono ?_
  rw [e]; exact Finset.le_sup (f := fun a => g (t - a) * 2 ^ m) (Finset.mem_Icc.2 (by omega))
end

variable (p : ℕ) {R : ℕ → Type} [∀ j, CommRing (R j)] (x : StageRingProduct R →+* Q) (I : ∀ i : StageIndex₂, Rep.{0} (R i.1) H ⥤ Rep.{0} (R i.1) G) (P : (∀ i : StageIndex₂, RepCochainComplex (R i.1) G) ⥤ ArtinAllFields.OperatorCalculus.Cx Q)

structure IsFredholmWord : Prop where
  out : ∀ b : ℕ, ∃ n : ℕ, ∀ (π : ∀ i : StageIndex₂, RepCochainComplex (R i.1) G) (U : π ⟶ π) (c : StageRingProduct R) (e r : ℕ), (∀ i, Within b (π i)) → c ∣ p ^ e → (∀ i k, SmallSlope.Fac (I i) (p ^ e) r ((U i).f k)) →
    ∀ d, Fit (x c • 1 - (p : Q) • hm (P.map U) d ^ n)

variable {p x I P} [IsArtinianRing Q] [Fintype ι]

theorem isFredholmWord_comp_functors [IsLocalRing A] [IsNoetherianRing A] [IsLocalRing Q] (f : A →+* Q) (nl : ∀ j, IsNilpotent (p : R j)) {x : StageRingProduct R →+* A} (ae : FactorsThroughGerm x) (nu : ¬ IsUnit (p : A)) (un : IsUnit (p : Q))
    (F F' : ∀ i : StageIndex₂, Rep.{0} (R i.1) G ⥤ Rep.{0} (R i.1) G) [∀ i, (F i).Additive] [∀ i, (F' i).Additive] (Φ Θ : ∀ i : StageIndex₂, Rep.{0} (R i.1) G ⥤ ArtinAllFields.OperatorCalculus.Cx (R i.1)) [∀ i, (Φ i).Additive]
    (T : ∀ i, ι → (onComplexes (F' i) ⟶ onComplexes (F' i))) (cm : ∀ i a b, T i a ≫ T i b = T i b ≫ T i a) (s : ∀ i : StageIndex₂, ι → R i.1) (eq : ∀ i, Θ i = F i ⋙ F' i ⋙ Φ i) {g : ℤ → ℕ}
    (h : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ (W W' : Rep.{0} (R i.1) H) (κ : W ⟶ W'), (∀ᶠ x in nhds (1 : H), W.ρ x = 1 ∧ W'.ρ x = 1) →
      ∀ (r b : ℕ) (s : W →ₗ[R i.1] Fin r → R i.1) (t : (Fin r → R i.1) →ₗ[R i.1] W') (e : W →ₗ[R i.1] W'), κ.hom.toLinearMap = t ∘ₗ s + p ^ b • e →
        ∀ m, RankAt (Ideal.Quotient.mk (.span {(p : R i.1) ^ b})) ((Θ i).map ((I i).map κ)) m (r * g m))
    {P₁ P₂ P₃} (e₁ : (Functor.pi fun i => onComplexes (F i)) = P₁) (e₂ : (Functor.pi fun i => Kos.ofNat (T i) (cm i) (s i) ⋙ kos) = P₂) (e₃ : Functor.pi (fun i => tot (Φ i)) ⋙ patchingFunctor (f.comp x) = P₃) :
    IsFredholmWord p (f.comp x) I (P₁ ⋙ P₂ ⋙ P₃) := by
  obtain ⟨m, hl⟩ := exists_eq' (a' := (Finset.univ (α := ι)).toList.length)
  refine ⟨fun b => ⟨(2 * (b + m) + 1) * 3, fun π U c e r z dv fc d => ?_⟩⟩
  have key {Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} (U : Y ⟶ Y) {n : ℕ} {r : ℤ → ℕ} (h : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ t, RankAt (Ideal.Quotient.mk (.span {(p : R i.1) ^ e})) ((U i ≫ ·)^[n] (𝟙 _)) t (r t)) :
      Fit (f.comp x c • 1 - (p : Q) • hm ((patchingFunctor (f.comp x)).map U) d ^ (n * 3)) := by
    rw [pow_mul, ← hm_iterate_comp_eq_pow _ n, ← map_iter]
    exact fit_hm_patF_of_rankAt f nl ae nu un dv _ (h.mono fun i h t => ArtinAllFields.OperatorCalculus.RieszCalculus.of_eq (h t) (map_iter (Pi.eval _ i) U n).symm) d
  subst e₃
  generalize patchingFunctor (f.comp x) = P at key ⊢
  refine key ((Functor.pi fun i => tot (Φ i)).map (P₂.map (P₁.map U))) (r := fun t => (2 * (b + m) + 1) * (Finset.Icc (-(b + m : ℤ)) (b + m)).sup fun a => r * g (t - a) * 2 ^ m) (h.mono fun i h => ?_)
  have rk (j a) : RankAt (Ideal.Quotient.mk (.span {(p : R i.1) ^ e})) ((Θ i).map ((U i).f a)) j (r * g j) := by
    obtain ⟨W, W', κ, sm, ⟨s, t, y, k⟩, u, v, q⟩ := fc i a
    rw [q, Functor.map_comp, Functor.map_comp]
    exact ((h W W' κ sm r e s t y k j).postcomp _).precomp _
  rw [eq] at rk
  subst e₁ e₂
  exact (rank_kos (Φ i) ((Kos.ofNat (T i) (cm i) (s i)).map ((onComplexes (F i)).map (U i))) (fun a l => (F' i).map_isZero ((F i).map_isZero (z i a l))) (r * g ·) rk hl :)

theorem IsFredholmWord.lifts [∀ i, (I i).Additive] (fr : IsFredholmWord p x I P) {τ : κ → (P ⟶ P)} (t : Tri x P τ)
    (null : ∀ (V : ∀ i : StageIndex₂, RepCochainComplex (R i.1) G) (f : V ⟶ V), (∀ i, Nonempty (Homotopy (f i) 0)) → Htpy (P.map f) 0) (Z : ∀ i : StageIndex₂, Kos ι (Rep.{0} (R i.1) G)) (z : ∀ i, Within 0 (Z i).C)
    (c : ∀ i : StageIndex₂, ι → R i.1) (dv : ∀ a, ∃ b : ℕ, ∀ i, c i a ∣ p ^ b) (l : List ι) (cp : ∀ b : ℕ, ∃ r, ∀ i, SmallSlope.WordFactorsDegreewise (I i) (Z i) (p ^ b) r (c i) l) :
    Lifts P τ (V := fun i => (Z i).C) (K := fun i => kos.obj (Z i)) fun i => (Z i).incl _ := by
  obtain ⟨w, a, b, dv, w0, hw⟩ : ∃ (w : FreeAlgebra Q ι) (a : StageRingProduct R) (b : ℕ), a ∣ p ^ b ∧ FreeAlgebra.lift Q (0 : ι → Q) w = x a ∧
      ∀ Z d, FreeAlgebra.lift Q (ops P Z d) w = hm (P.map fun i => SmallSlope.word (c i) (Z i).U l) d := by
    clear cp
    induction l with
    | nil => exact ⟨1, 1, 0, one_dvd _, by simp, fun Z d => (map_one _).trans congr($((congrArg (homologyMap · d) (P.map_id fun i => (Z i).C)).trans (homologyMap_id _ d)).hom).symm⟩
    | cons k l ih =>
      obtain ⟨w, a, b, d, w0, hw⟩ := ih
      obtain ⟨b', d'⟩ := dv k
      refine ⟨w * (.ι Q k + x (c · k) • 1), a * (c · k), b + b', pow_add (p : StageRingProduct R) b b' ▸ mul_dvd_mul d (pi_dvd_iff.2 d'), by simp [w0], fun Z d => ?_⟩
      have key {V : ∀ i : StageIndex₂, RepCochainComplex (R i.1) G} (f g h : V ⟶ V) (e : ∀ i, h i = f i + c i k • 𝟙 _) : hm (P.map g) d * (hm (P.map f) d + x (c · k) • 1) = hm (P.map (h ≫ g)) d := by
        simp only [hm, P.map_comp, t.aff f h (c · k) e, homologyMap_comp, homologyMap_add, homologyMap_smul₅, homologyMap_id]; rfl
      rw [map_mul, map_add, map_smul, map_one, hw, FreeAlgebra.lift_ι_apply]
      exact key (V := fun i => (Z i).C) (fun i => (Z i).U k) _ (fun i => (Z i).U k + c i k • 𝟙 _) fun _ => rfl
  obtain ⟨n, h⟩ := fr.1 (Finset.univ (α := ι)).toList.length
  refine t.lifts Z (w := x (p * a ^ n) • 1 - (p : Q) • w ^ n) Finset.univ.toList (fun s le d => ?_) (by simp [w0]) fun d k =>
    congr($(((null _ _ fun i => SmallSlope.isNullHomotopicOperator_koszul_cones (X := Z i) k).some.homologyMap_eq d).trans (homologyMap_zero _ _ d)).hom)
  obtain ⟨r, fc⟩ := cp (b * n + 1)
  rw [map_sub, map_smul, map_smul, map_one, map_pow _ w, hw]
  refine h _ _ _ (b * n + 1) (r * 2 ^ s.length) (fun i j lt => within_cones (z i) s j (by omega)) (by rw [pow_succ', pow_mul]; exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd dv n)) (fun i k => ?_) d
  have e (X : Kos ι (Rep.{0} (R i.1) G)) (l) : (SmallSlope.word (c i) X.U l).f k = SmallSlope.word (c i) (fun a => (X.U a).f k) l := by
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (((X.U a).f k + c i a • 𝟙 _) ≫ ·) ih
  rw [e]; exact (fc i).cones s k

end ArtinAllFields.EF.An.RieszTheory
