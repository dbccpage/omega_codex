import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexLimit
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexCone
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexRank
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FiniteFreeModel
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Families
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PatchingDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
open Polynomial CochainComplex
section
variable {A A' : Type} [CommRing A] [CommRing A'] {u : A} {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} {r : ℤ → ℕ}

theorem Betti.coeff (h : Betti u Y r) {φ : A →+* A'} (C : ArtinAllFields.OperatorCalculus.Coeff φ) : Betti (φ u) (C.cx.obj Y) r := fun i => (h i).imp fun k h => by
  rw [← map_pow, ← C.cx.map_id, ← C.coeffComplex_map_smul]
  exact C.rankAt (h.of_ker (fun a (e : a = 0) => by rw [e, map_zero]) fun _ u => u.map φ)

theorem Betti.rankAt (h : Betti u Y r) (hu : IsUnit u) (i) : ArtinAllFields.OperatorCalculus.RankAt (.id A) (𝟙 Y) i (r i) := (h i).elim fun k h => h.of_smul (hu.pow k)

theorem Betti.retract (h : Betti u Y r) {f : Y ⟶ Y'} {g : Y' ⟶ Y} {k : ℕ} (e : ArtinAllFields.OperatorCalculus.Htpy (g ≫ f) (u ^ k • 𝟙 _)) : Betti u Y' r := fun i => by
  obtain ⟨m, h⟩ := h i
  refine ⟨m + k, (ArtinAllFields.OperatorCalculus.RieszCalculus.near ?_).1 ((h.postcomp f).precomp g)⟩
  simpa [smul_sub, smul_smul, pow_add] using (e.null (.id A) i).smul (u ^ m)

theorem Isog.betti {f : Y ⟶ Y'} {k : ℕ} (h : Isog (u ^ k) f) : Betti u Y r ↔ Betti u Y' r := h.elim fun _ e => ⟨(·.retract e.2), (·.retract e.1)⟩
theorem Isog.isHomotopyEquivalence_of_isog_of_isUnit {f : Y ⟶ Y'} (h : Isog u f) (hu : IsUnit u) : IsHomotopyEquivalence f := by
  obtain ⟨g, ⟨a⟩, ⟨b⟩⟩ := h
  obtain ⟨v, e⟩ := hu.exists_left_inv
  exact ⟨⟨f, v • g, by simpa [smul_smul, e] using a.smul v, by simpa [smul_smul, e] using b.smul v⟩, rfl⟩
theorem Betti.cone {r'} (h : Betti u Y r) (h' : Betti u Y' r') (f : Y ⟶ Y') : Betti u (mappingCone f) fun i => r (i + 1) + r' i := fun i => by
  obtain ⟨k, h⟩ := h (i + 1)
  obtain ⟨m, h'⟩ := h' i
  obtain ⟨g, s⟩ : ∃ g : mappingCone f ⟶ Y⟦(1 : ℤ)⟧, CyclicPatchedModules.IsSplit (mappingCone.inr f) g := ⟨_, (mappingCone.triangleRotateShortComplex f).zero, fun n =>
    let s := mappingCone.triangleRotateShortComplexSplitting f n; ⟨s.r, s.s, s.f_r, s.s_g, s.id⟩⟩
  replace h : ArtinAllFields.OperatorCalculus.RankAt (.id A) (u ^ k • 𝟙 (Y⟦(1 : ℤ)⟧)) i (r (i + 1)) :=
    ArtinAllFields.OperatorCalculus.RieszCalculus.rankAt_iff.2 ((ArtinAllFields.OperatorCalculus.RieszCalculus.rankAt_iff.1 h).imp fun _ h => ⟨h.1, ((ArtinAllFields.OperatorCalculus.RieszCalculus.HasRankModIdealHomotopy.shift 1).2 h.2).of_eq (by simp)⟩)
  exact ⟨m + k, ArtinAllFields.OperatorCalculus.RieszCalculus.of_eq (ArtinAllFields.OperatorCalculus.RieszCalculus.ghost (x := .id A) (i := i) (r := r (i + 1)) (r' := r' i) (α := u ^ k • 𝟙 _) (β := u ^ m • 𝟙 _) (CyclicPatchedModules.Compression₂.weakKer s)
    (by simpa using h.precomp g) (by simpa using h'.postcomp (mappingCone.inr f))) (by simp; module)⟩

theorem Betti.exists_free (h : Betti u Y r) (hu : IsUnit u) (bd : ∃ b, ∀ i > b, Subsingleton (Y.X i)) : ∃ P : ArtinAllFields.OperatorCalculus.Cx A,
    (∀ i, Module.Free A (P.X i) ∧ Module.Finite A (P.X i)) ∧ (∃ b, ∀ i > b, Subsingleton (P.X i)) ∧ Nonempty (HomotopyEquiv P Y) :=
  FiniteFreeModel.exists_free (fun i => ⟨_, h.rankAt hu i⟩) bd.choose_spec

theorem Betti.exists_minimal [IsLocalRing A] (h : Betti u Y r) (hu : IsUnit u) (bd : ∃ b, ∀ i > b, Subsingleton (Y.X i)) : ∃ P : ArtinAllFields.OperatorCalculus.Cx A,
    (∀ i, Module.Free A (P.X i) ∧ Module.Finite A (P.X i) ∧ Module.finrank A (P.X i) ≤ r i) ∧
      (∀ i j, LinearMap.range (P.d i j).hom ≤ IsLocalRing.maximalIdeal A • ⊤) ∧ Nonempty (HomotopyEquiv P Y) := by
  obtain ⟨P, ff, -, ⟨e⟩⟩ := h.exists_free hu bd
  obtain ⟨_, _⟩ := forall_and.1 ff
  obtain ⟨Q, m, ff, ⟨e'⟩⟩ := FiniteFreeModel.exists_min P
  replace e := e'.trans e
  have b := h.retract (k := 0) (f := e.inv) (g := e.hom) ⟨by simpa using e.homotopyHomInvId⟩
  exact ⟨Q, fun i => have := (ff i).2; ⟨(ff i).1, this, FiniteFreeModel.finrank_le m (b.rankAt hu i)⟩, m, ⟨e⟩⟩

theorem Betti.integral [IsNoetherianRing A] (h : Betti u Y r) (f : End Y) (i : ℤ) :
    ∃ (Q : A[X]) (k : ℕ), Q.Monic ∧ ArtinAllFields.OperatorCalculus.RankAt (.id A) (u ^ k • aeval f Q : End Y) i 0 := by
  obtain ⟨k, h⟩ := h i
  obtain ⟨s, t, c⟩ := FiniteFreeModel.rank_id h
  let L : (Y ⟶ Y) →ₗ[A] Module.End A (Fin (r i) → A) := ⟨⟨fun g => (t ≫ g.f i ≫ s).hom, fun _ _ => by simp⟩, fun _ _ => by simp⟩
  have z (g : Y ⟶ Y) (e : t ≫ g.f i ≫ s = 0) : ArtinAllFields.OperatorCalculus.RankAt (.id A) (u ^ (k + k) • g) i 0 :=
    ArtinAllFields.OperatorCalculus.RieszCalculus.HasRankModIdealHomotopy.rankAt ⟨0, by simpa [reassoc_of% e, smul_smul, pow_add] using (c.comp (.refl g)).comp c, .zero⟩
  obtain ⟨Q, m, e⟩ := FiniteFreeModel.exists_monic (L ∘ₗ (aeval (R := A) f).toLinearMap)
  exact ⟨Q, _, m, z _ (ModuleCat.hom_ext e)⟩
end

variable {p N : ℕ} [Fact p.Prime] {K A A' H ι : Type} [Group H] [Field K] [NumberField K] [CommRing A] [CommRing A'] {R : ℕ → Type} [∀ j, CommRing (R j)]

theorem isSt_st [IsLocalRing A] [IsNoetherianRing A] (h : ¬ IsUnit (p : A)) (j) : IsSt p (TruncatedStageRing A j) := by
  have : Nontrivial (A ⧸ IsLocalRing.maximalIdeal A ^ (j + 1)) := Ideal.Quotient.nontrivial_iff.2
    (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top (Ideal.pow_le_self j.succ_ne_zero))
  have su := Ideal.Quotient.mk_surjective (I := IsLocalRing.maximalIdeal A ^ (j + 1))
  have l := IsLocalRing.of_surjective' _ su
  refine ⟨l, (isArtinianRing_iff_isNilpotent_maximalIdeal (A ⧸ IsLocalRing.maximalIdeal A ^ (j + 1))).2 ⟨j + 1, ?_⟩, j + 1,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow (I := IsLocalRing.maximalIdeal A) h _)⟩
  rw [← IsLocalRing.map_maximalIdeal_of_surjective _ su, ← Ideal.map_pow]; exact Ideal.map_quotient_self _
variable (A) in
theorem isLim_lim [IsLocalRing A] [IsNoetherianRing A] : Pat.IsLim (Λ := ArtinSoluble.UltraRing (ArtinSoluble.UltraRing A)) StageUltrafilter₃ (lim A) := Tot.isLim A
theorem factorsThroughGerm_of_isLim [IsLocalRing A] {x : StageRingProduct R →+* A} (h : Pat.IsLim StageUltrafilter₃ x) : FactorsThroughGerm x := fun a e =>
  let ⟨_, _, _, k⟩ := h.ker; (k a).2 fun _ => e.mono fun _ e => e ▸ zero_mem _
theorem FactorsThroughGerm.comp {x : StageRingProduct R →+* A} (h : FactorsThroughGerm x) (f : A →+* A') : FactorsThroughGerm (f.comp x) := fun a e => by simp [h a e]

theorem existsUnique_point {W : Type} [CommRing W] [ArtinSoluble.CA.IsCNL W] [ArtinSoluble.CA.IsCNL A] [ArtinSoluble.CA.IsCNL A'] (a : W →+* A) [IsLocalHom a]
    (res : Function.Surjective ((IsLocalRing.residue A).comp a)) (f : A →+* A') [IsLocalHom f] (g : OO W →+* A')
    (e : ∀ w, g (Pat.ultraLimitHom W fun _ => w) = f (a w)) :
    ∃! h : OO A →+* A', (∀ z, h (Pat.ultraLimitHom A fun _ => z) = f z) ∧ ∀ w : StageIndex₂ → W, h (Pat.ultraLimitHom A (a ∘ w)) = g (Pat.ultraLimitHom W w) := by
  have le (n : ℕ) : (IsLocalRing.maximalIdeal A ^ n).map f ≤ IsLocalRing.maximalIdeal A' ^ n := by
    rw [Ideal.map_pow]; exact Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le f) n
  have sep {z} (h : ∀ n : ℕ, z ∈ (IsLocalRing.maximalIdeal A ^ n).map f) : z = 0 :=
    (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal A').ne_top).le (Ideal.mem_iInf.2 fun n => le n (h n))
  obtain ⟨h, k⟩ := CompletedFamilies.exists_ext res (g := g.comp (Pat.ultraLimitHom W)) _ le e
  have ker : RingHom.ker (Pat.ultraLimitHom A) ≤ RingHom.ker h := fun z m => sep fun n => by
    let w (i) : W := if z i ∈ IsLocalRing.maximalIdeal A ^ n then 0 else 1
    have : Pat.ultraLimitHom W w = 0 := Tot.ultralimit_eq_zero_iff₂.2 fun _ => (Tot.ultralimit_eq_zero_iff₂.1 m n).mono fun i m => by simp [w, m]
    simpa [k.2, this] using CompletedFamilies.map_mem k.1 (J := IsLocalRing.maximalIdeal A ^ n) (z := z - a ∘ w * z) fun i => by
      by_cases m : z i ∈ IsLocalRing.maximalIdeal A ^ n <;> simp [w, m]
  obtain ⟨H, hH⟩ : ∃ H : OO A →+* A', ∀ z, H (Pat.ultraLimitHom A z) = h z := ⟨_, (Pat.ultraLimitHom A).liftOfSurjective_comp_apply Tot.ultralimit_surjective ⟨h, ker⟩⟩
  exact ⟨H, by simp only [hH]; exact k, fun H' k' => RingHom.ext (Tot.ultralimit_surjective.forall.2 fun z =>
    (sub_eq_zero.1 (sep (CompletedFamilies.Ext.sub_mem res (g := g.comp (Pat.ultraLimitHom W)) (h := H'.comp (Pat.ultraLimitHom A)) k' k z))).trans (hH z).symm)⟩

variable (X : Side p K) (S : ℕ → Set (Pl K)) (x : StageRingProduct R →+* A) (𝔅 : ∀ i : StageIndex₂, Set (GA K N × H × R i.1)) (𝒜 : ℕ → Set (Pos K))
  {V V' : ∀ i : StageIndex₂, RepCochainComplex (R i.1) H} (f g : V ⟶ V') (T T' : ∀ i : StageIndex₂, Oper N (R i.1) X (S i.2))

theorem patch_linear (a b : StageRingProduct R) :
    (patch X S x 𝔅 𝒜).map (X := V) (Y := V') (fun i => a i • f i + b i • g i) = x a • (patch X S x 𝔅 𝒜).map f + x b • (patch X S x 𝔅 𝒜).map g :=
  Tot.pt_linear x (fun i : StageIndex₂ => chains X (S i.2) (𝔅 i) (𝒜 i.2)) f g a b
theorem patch_congr (h : FactorsThroughGerm x) (e : ∀ᶠ i in StageUltrafilter₃, f i = g i) : (patch X S x 𝔅 𝒜).map f = (patch X S x 𝔅 𝒜).map g :=
  h.map_congr (e.mono fun i e => congrArg (tot (chains X (S i.2) (𝔅 i) (𝒜 i.2))).map e)
theorem patch_htpy (h : FactorsThroughGerm x) (e : ∀ᶠ i in StageUltrafilter₃, Nonempty (Homotopy (f i) (g i))) : ArtinAllFields.OperatorCalculus.Htpy ((patch X S x 𝔅 𝒜).map f) ((patch X S x 𝔅 𝒜).map g) :=
  h.map_htpy (e.mono fun i e => tot_htpy (chains X (S i.2) (𝔅 i) (𝒜 i.2)) e)
theorem patch_above {b : ℤ} (h : ∀ i, ∀ k > b, Limits.IsZero ((V i).X k)) : ∀ k > b, Subsingleton (((patch X S x 𝔅 𝒜).obj V).X k) := fun k l =>
  Tot.subsingleton_patF_obj_X_of_isZero x _ k fun i => isZero_tot (Φ := chains X (S i.2) (𝔅 i) (𝒜 i.2)) fun a c e =>
    (lt_or_ge b a).elim (fun m => Tot.isZero_obj (h i a m)) fun m => Tot.isZero_cx_X_of_pos _ (by omega)

theorem patchOp_one (h : ∀ m, X.IsSupp (S m) (𝒜 m)) : patchOp X S x 𝔅 𝒜 1 = 1 := by
  simp only [patchOp, Pi.one_apply, Tot.nat_one _ _ (h _)]; exact Tot.op_id x fun i : StageIndex₂ => chains X (S i.2) (𝔅 i) (𝒜 i.2)
theorem patchOp_mul : patchOp X S x 𝔅 𝒜 (T * T') = patchOp X S x 𝔅 𝒜 T * patchOp X S x 𝔅 𝒜 T' := by
  simp only [patchOp, Pi.mul_apply, Tot.nat_mul]; exact Tot.op_comp x (fun i : StageIndex₂ => chains X (S i.2) (𝔅 i) (𝒜 i.2)) _ _
theorem patchOp_add : patchOp X S x 𝔅 𝒜 (T + T') = patchOp X S x 𝔅 𝒜 T + patchOp X S x 𝔅 𝒜 T' := by
  simp only [patchOp, Pi.add_apply, Tot.nat_add]; exact Tot.op_add x (fun i : StageIndex₂ => chains X (S i.2) (𝔅 i) (𝒜 i.2)) _ _
theorem patchOp_smul (a : StageRingProduct R) : patchOp X S x 𝔅 𝒜 (fun i => a i • T i) = x a • patchOp X S x 𝔅 𝒜 T := by
  simp only [patchOp, Tot.nat_smul]; exact Tot.op_smul x (fun i : StageIndex₂ => chains X (S i.2) (𝔅 i) (𝒜 i.2)) a _
theorem patchOp_congr (h : FactorsThroughGerm x) (e : ∀ᶠ i in StageUltrafilter₃, T i = T' i) : patchOp X S x 𝔅 𝒜 T = patchOp X S x 𝔅 𝒜 T' :=
  NatTrans.ext (funext fun V => h.map_congr (e.mono fun i e => congrArg (fun T => (totMap (Oper.nat (𝔅 i) T (𝒜 i.2))).app (V i)) e))

theorem patchOp_htpy (h : FactorsThroughGerm x) (e : ∀ᶠ i in StageUltrafilter₃, (T i - T' i).Null) (V) :
    ArtinAllFields.OperatorCalculus.Htpy ((patchOp X S x 𝔅 𝒜 T).app V) ((patchOp X S x 𝔅 𝒜 T').app V) :=
  h.map_htpy (e.mono fun i e => (Tot.naturallyHomotopic_of_null_sub (𝔅 i) (𝒜 i.2) _ _ e).tot (V i))

theorem patchRes_op {𝒜'} (le : 𝒜' ≤ 𝒜) (h : ∀ m, X.IsSupp (S m) (𝒜 m) ∧ X.IsSupp (S m) (𝒜' m)) :
    Carries (patchRes X S x 𝔅 le) (patchOp X S x 𝔅 𝒜) (patchOp X S x 𝔅 𝒜') := fun T =>
  (Tot.op_comp x _ (fun i => (T i).nat (𝔅 i) (𝒜 i.2)) fun i => chainsRestrict X _ _ (le i.2)).symm.trans <| .trans
    (by exact congrArg (Tot.op x _) (funext fun i => NatTrans.ext (funext fun V => ((T i).chMap_on (𝔅 i) (𝟙 V) (le i.2) (h i.2).1 (h i.2).2).symm)))
    (Tot.op_comp x _ (fun i => chainsRestrict X (S i.2) (𝔅 i) (le i.2)) fun i => (T i).nat (𝔅 i) (𝒜' i.2))

theorem nonempty_patF_comp_tens_iso (φ : A →+* A') : Nonempty (patchingFunctor x ⋙ (ArtinAllFields.OperatorCalculus.tens φ).cx ≅ patchingFunctor (φ.comp x)) :=
  ⟨Functor.associator _ (ArtinAllFields.OperatorCalculus.tens x).cx _ ≪≫ Functor.isoWhiskerLeft _ (Tot.tens_comp x φ).some⟩

theorem patch_cone : ∃ e : (patch X S x 𝔅 𝒜).obj (fun i => mappingCone (f i)) ≅ mappingCone ((patch X S x 𝔅 𝒜).map f),
    (patch X S x 𝔅 𝒜).map (X := V') (fun i => mappingCone.inr (f i)) ≫ e.hom = mappingCone.inr _ ∧
    Carries e.hom (fun T => (patchOp X S x 𝔅 𝒜 T).app _) fun T => mappingCone.map _ _ _ _ ((patchOp X S x 𝔅 𝒜 T).naturality f) :=
  have c : Tot.Cones (patch X S x 𝔅 𝒜) (patchOp X S x 𝔅 𝒜) := Tot.cones x _ fun (T : ∀ i : StageIndex₂, Oper N (R i.1) X (S i.2)) i => (T i).nat (𝔅 i) (𝒜 i.2)
  ⟨c.e f, c.inr f, c.op f⟩

def patchKos (Φ : (∀ i : StageIndex₂, RepCochainComplex (R i.1) H) ⥤ ArtinAllFields.OperatorCalculus.Cx A) (Z : ∀ i : StageIndex₂, Kos ι (Rep.{0} (R i.1) H)) : Kos ι (ModuleCat.{0} A) :=
  ⟨Φ.obj fun i => (Z i).C, fun a => Φ.map fun i => (Z i).U a, fun a b =>
    (Φ.map_comp _ _).symm.trans (.trans (congrArg Φ.map (funext fun i => (Z i).comm a b)) (Φ.map_comp _ _))⟩

theorem patch_kos [Fintype ι] : ∃ e : ∀ Z : ∀ i : StageIndex₂, Kos ι (Rep.{0} (R i.1) H),
    (patch X S x 𝔅 𝒜).obj (fun i => kos.obj (Z i)) ≅ kos.obj (patchKos (patch X S x 𝔅 𝒜) Z),
    (∀ Z, Carries (e Z).hom (fun T => (patchOp X S x 𝔅 𝒜 T).app _) fun T =>
      kos.map ⟨(patchOp X S x 𝔅 𝒜 T).app _, fun _ => (patchOp X S x 𝔅 𝒜 T).naturality _⟩) ∧
    ∀ (Z Z' : ∀ i : StageIndex₂, Kos ι (Rep.{0} (R i.1) H)) (φ : ∀ i, Z i ⟶ Z' i) (ψ : patchKos (patch X S x 𝔅 𝒜) Z ⟶ patchKos (patch X S x 𝔅 𝒜) Z'), ψ.1 = (patch X S x 𝔅 𝒜).map (fun i => (φ i).1) →
      (patch X S x 𝔅 𝒜).map (X := fun i => kos.obj (Z i)) (Y := fun i => kos.obj (Z' i)) (fun i => kos.map (φ i)) ≫ (e Z').hom = (e Z).hom ≫ kos.map ψ := by
  have c : Tot.Cones (patch X S x 𝔅 𝒜) (patchOp X S x 𝔅 𝒜) := Tot.cones x _ fun (T : ∀ i : StageIndex₂, Oper N (R i.1) X (S i.2)) i => (T i).nat (𝔅 i) (𝒜 i.2)
  generalize patchOp X S x 𝔅 𝒜 = τ at c
  generalize patch X S x 𝔅 𝒜 = P at τ c
  obtain ⟨e, h₁, h₂⟩ := c.kos (Finset.univ (α := ι)).toList
  refine ⟨fun Z => ⟨(e Z).hom.1, (e Z).inv.1, congr($((e Z).hom_inv_id).1), congr($((e Z).inv_hom_id).1)⟩, fun Z T => congr($(h₁ Z T).1), fun Z Z' φ ψ k => ?_⟩
  obtain rfl : ψ = Tot.kosMap P φ := Subtype.ext k
  exact congr($(h₂ Z Z' φ).1)

end ArtinAllFields.EF.Sh
