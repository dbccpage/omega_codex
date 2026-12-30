import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Koszul
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Chart
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedBaseChange
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K ι ι' κ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype ι'] [Fintype κ] (X : Side p K)

theorem sq_map {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (F : 𝒞 ⥤ 𝒟) {A B C D : 𝒞} {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C} {d : C ⟶ D} (h : a ≫ b = c ≫ d) :
    F.map a ≫ F.map b = F.map c ≫ F.map d := by rw [← F.map_comp, h, F.map_comp]

theorem exists_assoc {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {M' M L : 𝒞} (e : M' ≅ M ⊗ L) : ∃ α : ∀ V, V ⊗ M' ≅ (V ⊗ M) ⊗ L,
    (∀ V W (f : V ⟶ W), f ▷ M' ≫ (α W).hom = (α V).hom ≫ f ▷ M ▷ L) ∧
    (∀ V t u, t ≫ e.hom = e.hom ≫ u ▷ L → V ◁ t ≫ (α V).hom = (α V).hom ≫ (V ◁ u) ▷ L) ∧
    ∀ V t u, t ≫ e.hom = e.hom ≫ M ◁ u → V ◁ t ≫ (α V).hom = (α V).hom ≫ (V ⊗ M) ◁ u :=
  ⟨fun V => whiskerLeftIso V e ≪≫ (α_ _ _ _).symm, fun _ _ f => sq_comp (whisker_exchange f e.hom).symm (associator_inv_naturality_left ..),
    fun V _ _ h => sq_comp (sq_map (tensorLeft V) h) (associator_inv_naturality_middle ..),
    fun V _ _ h => sq_comp (sq_map (tensorLeft V) h) (associator_inv_naturality_right ..)⟩

section
variable {R : Type} [CommRing R]

theorem tot_congr {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] (Φ Ψ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R) [Φ.Additive] [Ψ.Additive] (V W : CochainComplex 𝒞 ℤ)
    (e : ∀ a, Φ.obj (V.X a) ≅ Ψ.obj (W.X a)) (d : ∀ a b, Φ.map (V.d a b) ≫ (e b).hom = (e a).hom ≫ Ψ.map (W.d a b)) :
    ∃ E : (tot Φ).obj V ⟶ (tot Ψ).obj W, IsIso E ∧
      (∀ (T : Φ ⟶ Φ) (T' : Ψ ⟶ Ψ), (∀ a, T.app _ ≫ (e a).hom = (e a).hom ≫ T'.app _) → (totMap T).app V ≫ E = E ≫ (totMap T').app W) ∧
      (∀ (f : V ⟶ V) (g : W ⟶ W), (∀ a, Φ.map (f.f a) ≫ (e a).hom = (e a).hom ≫ Ψ.map (g.f a)) → (tot Φ).map f ≫ E = E ≫ (tot Ψ).map g) ∧
      ∀ (f : V ⟶ V) (T : Ψ ⟶ Ψ), (∀ a, Φ.map (f.f a) ≫ (e a).hom = (e a).hom ≫ T.app _) → (tot Φ).map f ≫ E = E ≫ (totMap T).app W := by
  let F := HomologicalComplex₂.totalFunctor (ModuleCat.{0} R) (.up ℤ) (.up ℤ) (.up ℤ)
  let E : (onComplexes Φ).obj V ≅ (onComplexes Ψ).obj W := HomologicalComplex.Hom.isoOfComponents e fun a b _ => (d a b).symm
  have k (α β h) := sq_map F (HomologicalComplex.hom_ext (α ≫ E.hom) (E.hom ≫ β) h)
  exact ⟨F.map E.hom, (F.mapIso E).isIso_hom, fun T T' => k ((NatTrans.mapHomologicalComplex T _).app V) ((NatTrans.mapHomologicalComplex T' _).app W),
    fun f g => k ((onComplexes Φ).map f) ((onComplexes Ψ).map g), fun f T => k ((onComplexes Φ).map f) ((NatTrans.mapHomologicalComplex T _).app W)⟩

variable {g : ι' → Gen K} {η : ι' → Polynomial R} {I : Ideal R} {S T : Set (Pl K)} {A : Set (Pos K)}

theorem norm_eq_one (h : IsChart p g η I) (j) : (Ideal.absNorm (g j).w.asIdeal : R) = 1 := by
  have z := Ideal.pow_mem_pow h.p_mem (depth p (g j).w)
  rw [h.deep, Ideal.mem_bot] at z
  obtain ⟨k, e⟩ : p ^ depth p (g j).w ∣ Ideal.absNorm (g j).w.asIdeal - 1 := (pow_dvd_pow p (Nat.div_le_self _ 2)).trans pow_padicValNat_dvd
  rw [← Nat.sub_one_add_one (mt Ideal.absNorm_eq_zero_iff.1 (g j).w.ne_bot), e]; simp [z]

variable (S T A) in
def Lowers (σ : κ ⊕ ι → ι') (V W : RepCochainComplex R (GA K N)) (U' : ι' → (V ⟶ V)) (U : ι → (W ⟶ W)) (H : κ → Oper N R X T) : Prop :=
  ∃ E : (tot (chains X S (idRel N R S) A)).obj V ⟶ (tot (chains X T (idRel N R T) A)).obj W, IsIso E ∧
    (∀ Z : Oper N R X S, (totMap (Z.nat _ A)).app V ≫ E = E ≫ (totMap ((Z.push (.id R) T).nat _ A)).app W) ∧
    (∀ a, (tot _).map (U' (σ (.inr a))) ≫ E = E ≫ (tot _).map (U a)) ∧ ∀ a, (tot _).map (U' (σ (.inl a))) ≫ E = E ≫ (totMap ((H a).nat _ A)).app W

theorem Lowers.sub {σ : κ ⊕ ι → ι'} {V W : RepCochainComplex R (GA K N)} {U' U H} (h : Lowers X S T A σ V W U' U H) (su : X.IsSupp T A) (s' : ι' → R) (s : ι → R)
    (e : ∀ a, s' (σ (.inr a)) = s a) :
    Lowers X S T A σ V W (fun a => U' a - s' a • 𝟙 _) (fun a => U a - s a • 𝟙 _) fun a => H a + (-s' (σ (.inl a))) • 1 := by
  obtain ⟨E, i, o, a, b⟩ := h
  refine ⟨E, i, o, fun k => by simp [a, e], fun k => ?_⟩
  rw [Tot.nat_add, Tot.nat_smul, Tot.nat_one _ _ su, totMap_add, totMap_smul, totMap_id]
  simp [b, sub_eq_add_neg]

theorem lowers_lat (lev : IsLev p S) (lev' : IsLev p T) (le : T ⊆ S) (hA : A = ∅ ∨ A = .univ) (V : RepCochainComplex R (GA K N)) {M' M : Rep.{0} R (GA K N)} {Q} (hQ : Q = S \ T)
    (h : ∀ a, IsAt T (V.X a ⊗ M)) (e : M' ≅ M ⊗ lat N R Q) (σ : κ ⊕ ι → ι') (U' : ι' → (M' ⟶ M')) (U : ι → (M ⟶ M)) (w : κ → Pl K) (n : κ → Fin N)
    (hw : ∀ a, w a ∈ Q ∧ (Ideal.absNorm (w a).asIdeal : R) = 1) (old : ∀ a, U' (σ (.inr a)) ≫ e.hom = e.hom ≫ U a ▷ _)
    (new : ∀ a, U' (σ (.inl a)) ≫ e.hom = e.hom ≫ _ ◁ latticeHecke N R Q (w a) (n a)) :
    Lowers X S T A σ ((onComplexes (tensorRight M')).obj V) ((onComplexes (tensorRight M)).obj V)
      (fun a => (NatTrans.mapHomologicalComplex ((tensoringRight _).map (U' a)) _).app V)
      (fun a => (NatTrans.mapHomologicalComplex ((tensoringRight _).map (U a)) _).app V) fun a => (-1 : R) ^ ((n a).1 + 1) • Oper.hecke X T (w a) (n a + 1) := by
  subst hQ
  obtain ⟨L, hL⟩ := chains_lat (N := N) (R := R) X lev lev' le hA
  obtain ⟨α, h₁, h₂, h₃⟩ := exists_assoc e
  obtain ⟨E, i, k₁, k₂, k₃⟩ := tot_congr (chains X S (idRel N R S) A) (chains X T (idRel N R T) A) ((onComplexes (tensorRight M')).obj V) ((onComplexes (tensorRight M)).obj V)
    (fun a => (chains X S _ A).mapIso (α (V.X a)) ≪≫ L _ (h a)) fun a b => sq_comp (sq_map _ (h₁ _ _ (V.d a b))) ((hL _ (h a)).1 _ (h b) _)
  refine ⟨E, i, fun Z => k₁ _ _ fun a => sq_comp ((Z.nat _ A).naturality (α (V.X a)).hom).symm ((hL _ (h a)).2.1 Z),
    fun j => k₂ _ _ fun a => sq_comp (sq_map _ (h₂ (V.X a) _ _ (old j))) ((hL _ (h a)).1 _ (h a) _),
    fun j => k₃ _ _ fun a => sq_comp (sq_map _ (h₃ (V.X a) _ _ (new j))) ?_⟩
  have sign {Y Y' : ArtinAllFields.OperatorCalculus.Cx R} {f : Y ⟶ Y'} {a : Y ⟶ Y} {b} {q k l : ℕ} (hq : (q : R) = 1) (e : (((-1) ^ k * q ^ l : ℤ) • a) ≫ f = f ≫ b) :
      a ≫ f = f ≫ ((-1 : R) ^ k • b) := by
    rw [Linear.comp_smul, ← e, ← Int.cast_smul_eq_zsmul R]; simp [hq, smul_smul, ← mul_pow]
  rw [Tot.nat_smul]
  exact sign (hw j).2 ((hL _ (h a)).2.2 _ (hw j).1 (n j))
end

variable {A : Type} [CommRing A] {R : ℕ → Type} [∀ j, CommRing (R j)] {x : StageRingProduct R →+* A} {S T : ℕ → Set (Pl K)} {𝒜 : ℕ → Set (Pos K)}

theorem exists_patchingFunctor_iso (ae : FactorsThroughGerm x) {Y Y' : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} (e : Y ⟶ Y') (h : ∀ᶠ i in StageUltrafilter₃, IsIso (e i)) : ∃ E : (patchingFunctor x).obj Y ≅ (patchingFunctor x).obj Y',
    ∀ (a : ∀ i, Y i ⟶ Y i) (b : ∀ i, Y' i ⟶ Y' i), (∀ᶠ i in StageUltrafilter₃, a i ≫ e i = e i ≫ b i) → (patchingFunctor x).map a ≫ E.hom = E.hom ≫ (patchingFunctor x).map b := by
  have := ae.map_isIso h
  refine ⟨asIso ((patchingFunctor x).map e), fun (a : Y ⟶ Y) (b : Y' ⟶ Y') k => ?_⟩
  rw [asIso_hom, ← Functor.map_comp, ← Functor.map_comp]; exact ae.map_congr k

theorem lowers_kos (ae : FactorsThroughGerm x) (σ : κ ⊕ ι ≃ ι') (Z' : ∀ i : StageIndex₂, Kos ι' (Rep.{0} (R i.1) (GA K N))) (Z : ∀ i : StageIndex₂, Kos ι (Rep.{0} (R i.1) (GA K N)))
    (H : κ → ∀ i : StageIndex₂, Oper N (R i.1) X (T i.2)) (h : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, Lowers X (S i.2) (T i.2) (𝒜 i.2) σ (Z' i).C (Z i).C (Z' i).U (Z i).U (H · i))
    (U : κ → _) (hU : ∀ a, (patchOp X T x (fun i => idRel N _ (T i.2)) 𝒜 (H a)).app (fun i => kos.obj (Z i)) = U a) : ∃ comm,
    let W : Kos κ (ModuleCat.{0} A) := ⟨(patch X T x (fun i => idRel N _ (T i.2)) 𝒜).obj fun i => kos.obj (Z i), U, comm⟩
    ∃ e : (patch X S x (fun i => idRel N _ (S i.2)) 𝒜).obj (fun i => kos.obj (Z' i)) ≅ kos.obj W, ∀ O : ∀ i : StageIndex₂, Oper N (R i.1) X (S i.2), ∃ t : W ⟶ W,
      t.1 = (patchOp X T x _ 𝒜 fun i => (O i).push (.id _) _).app _ ∧ (patchOp X S x _ 𝒜 O).app _ ≫ e.hom = e.hom ≫ kos.map t := by
  obtain ⟨e, h⟩ := Filter.skolem.1 h
  obtain ⟨E, k⟩ := exists_patchingFunctor_iso ae e (h.mono fun _ => And.left)
  obtain ⟨P', c', -⟩ := patch_kos (ι := ι') X S x (fun i => idRel N _ (S i.2)) 𝒜
  obtain ⟨P, c, -⟩ := patch_kos (ι := ι) X T x (fun i => idRel N _ (T i.2)) 𝒜
  have old (a) := k _ _ (h.mono fun i h => h.2.2.1 a)
  have new (a) := k _ _ (h.mono fun i h => h.2.2.2 a)
  obtain ⟨comm, G, hG⟩ := kos_steps (patchKos (patch X S x (fun i => idRel N _ (S i.2)) 𝒜) Z') (patchKos (patch X T x (fun i => idRel N _ (T i.2)) 𝒜) Z)
    σ E (P Z) U old fun a => ⟨Tot.kosOp (patchOp X T x _ 𝒜 (H a)) Z, new a, by rw [← hU]; exact c Z (H a)⟩
  refine ⟨comm, P' Z' ≪≫ G, fun O => ?_⟩
  have := k _ _ (h.mono fun i h => h.2.1 (O i))
  obtain ⟨s, a, b⟩ := hG (Tot.kosOp (patchOp X S x _ 𝒜 O) Z') (Tot.kosOp (patchOp X T x _ 𝒜 fun i => (O i).push (.id _) _) Z) _ this (c Z _)
  exact ⟨s, a, sq_comp (c' Z' O) b⟩

theorem patchOp_affine {H : Type} [Group H] (𝔅 : ∀ i : StageIndex₂, Set (GA K N × H × R i.1)) (su : ∀ m, X.IsSupp (T m) (𝒜 m)) (O : ∀ i : StageIndex₂, Oper N (R i.1) X (T i.2))
    (k : ℕ) (s : StageRingProduct R) (V) : (patchOp X T x 𝔅 𝒜 fun i => (-1 : R i.1) ^ k • O i + (-s i) • 1).app V = (-1 : A) ^ k • (patchOp X T x 𝔅 𝒜 O).app V - x s • 𝟙 _ := by
  have := (patchOp_add X T x 𝔅 𝒜 _ _).trans (congrArg₂ (· + ·) (patchOp_smul X T x 𝔅 𝒜 O ((-1) ^ k)) (patchOp_smul X T x 𝔅 𝒜 1 (-s)))
  rw [patchOp_one X T x 𝔅 𝒜 su, x.map_pow, x.map_neg, x.map_neg, x.map_one] at this
  rw [sub_eq_add_neg, ← neg_smul]; exact NatTrans.congr_app this V

end ArtinAllFields.EF.Sh.PatchedBaseChange
