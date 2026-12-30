import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.HeckeCentral
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.KoszulRetract
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.StageComplex
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Partition
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ZetaOperator
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.AutomorphicLocus
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ RankInduction₂.Fr IsLocalRing
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {W O Q k : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing O] [IsCoef p O] [CommRing Q]
  [Field k] {𝔣 : RankInduction₂.Frame W n S} (ν : Purity₃.NumberedSplittingAlgebra 𝔣) {𝔭 𝔷 : Ideal (𝒰 (OO W) D.K n)}

open CategoryTheory
variable {W₀ : Type} [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] [Algebra W₀ W] {𝒪 : OrdTh D.E W₀} {𝔫 : Sh.Num D.K}
seal Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.ordWild

section
variable {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {x : StageRingProduct R →+* Q} {y : Datum (n + 1) (StageRingProduct R) S}

unseal Sh.Num.cx Sh.Num.op in
theorem operator_congr_of_eventually_eq (ae : FactorsThroughGerm x) {T U : 𝔫.Ops (n + 1) S R} (h : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, T i = U i) : 𝔫.sop ⊥ x y T = 𝔫.sop ⊥ x y U := by
  have : 𝔫.op x ⊥ T = 𝔫.op x ⊥ U := by apply patchOp_congr; exacts [ae, h]
  unfold Sh.Num.sop; rw [this]

theorem exists_ringHom_eq_sop_asHom : ∃ f : 𝔫.Ops (n + 1) S R →+* End (𝔫.borelChartComplex ⊥ x y), ⇑f = fun T => (𝔫.sop ⊥ x y T).asHom := InductionComplexes.opHom S 𝔫 x ((𝔫.sharp y).obj (𝔫.ordWild y))

theorem exists_homotopyEquiv_sop_comm_push {R' : ℕ → Type} [∀ j, CommRing (R' j)] [∀ j, Algebra ℤ_[p] (R' j)] (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1) [∀ j, IsSt p (R' j)] (ok : y.Ok) {x' : StageRingProduct R' →+* Q}
    (ae : FactorsThroughGerm x') (e : x = x'.comp (sqMap φ)) {z : Datum (n + 1) (StageRingProduct R') S} (okz : z.Ok) (s : z.Same (y.map (sqMap φ))) :
    ∃ c : HomotopyEquiv (𝔫.borelChartComplex ⊥ x y) (𝔫.borelChartComplex ⊥ x' z), ∀ T, (𝔫.sop ⊥ x y T).asHom ≫ c.hom = c.hom ≫ (𝔫.sop ⊥ x' z (𝔫.push S φ T)).asHom := by
  obtain ⟨_, ⟨c, rfl⟩, h⟩ := NumberedRoots.exists_homotopyEquivalence_ordWild_scx 𝔫 φ ok ae e okz s
  exact ⟨c, h⟩

variable [∀ j, Algebra W₀ (R j)]

variable (𝒪) in
theorem katz_std (ok : y.Ok) (i : StageIndex₂) {la : _ → R i.1} (h : ArtinAllFields.Cx.IsClassFn (𝔫.lev S i.2) la) : 𝔫.X.IsStdZ (𝔫.lev S i.2) (StageRingComparison.ker (n + 1) (R i.1) (𝔫.kr 𝒪 i.2)) la :=
  ArtinAllFields.Cx.Side.isStdZ (𝔫.isLev S _) (ok.ring i.1).nil (StageRingComparison.isKernel _ (ok.ring i.1).nil) h

theorem sum_smul_mem_cent_of_htpy_comm {E : Type*} [Ring E] {B : Type} [CommRing B] {Y : ArtinAllFields.OperatorCalculus.Cx Q} {a : E → (Y ⟶ Y)} (hom : ∃ f : E →+* End Y, ⇑f = a) {s : Set E} {e : E →₀ B} (g : B →+* Q)
    (su : ∀ T ∈ e.support, T ∈ Submonoid.closure s) {U} (h : ∀ T ∈ s, ArtinAllFields.OperatorCalculus.Htpy (a (U * T)) (a (T * U))) : End.of (e.sum fun T c => g c • a T) ∈ homotopyCentralizer (a U) := by
  obtain ⟨f, rfl⟩ := hom
  simp only [f.map_mul] at h
  exact (homotopyCentralizer (f U)).sum_mem (t := e.support) fun T m => (homotopyCentralizer (f U)).smul_mem ((Submonoid.closure_le (S := (homotopyCentralizer (f U)).toSubmonoid.comap f)).2 h (su T m)) (g (e T))

unseal Sh.Num.cx Sh.Num.op in
theorem letter_comm {A : Type} [CommRing A] [IsLocalRing A] {x₀ : StageRingProduct R →+* A} (ok : y.Ok) (ae : FactorsThroughGerm x) (v i) : ∀ T ∈ 𝔫.letters (n + 1) S 𝒪 x₀,
    ArtinAllFields.OperatorCalculus.Htpy (𝔫.sop ⊥ x y (𝔫.hecke _ S R v i * T)).asHom (𝔫.sop ⊥ x y (T * 𝔫.hecke _ S R v i)).asHom := by
  rintro _ ⟨l, la, -, ap, rfl⟩
  apply patchOp_htpy
  exacts [ae, .of_forall fun j => Oper.hecke_zeta (katz_std 𝒪 ok j (ap.cls j)) _ _]
end

theorem carry_words {E E' : Type*} [Ring E] [Ring E'] {L : Type} {Y Y' : ArtinAllFields.OperatorCalculus.Cx Q} {a : E → (Y ⟶ Y)} {b : E' → (Y' ⟶ Y')} (ha : ∃ f : E →+* End Y, ⇑f = a)
    (hb : ∃ f : E' →+* End Y', ⇑f = b) {c : Y ⟶ Y'} {φ : E → E'} (h : ∀ T, a T ≫ c = c ≫ b (φ T)) (z : L → E) (l : List L) :
    a (l.map z).prod ≫ c = c ≫ b (l.map fun l => φ (z l)).prod := by
  obtain ⟨⟨f, rfl⟩, g, rfl⟩ := And.intro ha hb
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.prod_cons, map_mul]; exact ((f _).asHom ≫= h _).trans (ih =≫ g _)

variable (dp : S.IsDeep)
include dp

variable (𝔫) in
set_option maxHeartbeats 800000 in
theorem exists_homotopyEquiv_intertwining (f : OO ν.Λ →+* Q) {x : _ →+* Q} (hx : ∀ a, x a = f (ν.oo (Sh.lim 𝔣.Λ a))) : ∃ c : HomotopyEquiv (𝔫.borelChartComplex ⊥ x 𝔣.y.st) (𝔫.borelChartComplex ⊥ (f.comp (Sh.lim _)) ν.y.st),
    ∀ T, (𝔫.sop ⊥ x 𝔣.y.st T).asHom ≫ c.hom = c.hom ≫ (𝔫.sop ⊥ (f.comp (Sh.lim _)) ν.y.st (ν.push 𝔫 T)).asHom := by
  have := (ν.isOk dp).ring
  have x : x = (f.comp (Sh.lim _)).comp (Sh.sqMap (R := TruncatedStageRing 𝔣.Λ) (R' := TruncatedStageRing ν.Λ) fun i => (ν.st i.1).toRingHom) := RingHom.ext fun a => (hx a).trans (congrArg f (ν.ultrapowerMap_lim a))
  refine exists_homotopyEquiv_sop_comm_push _ (InductionComplexes.frame_datum_valid_of_isDeep 𝔣 dp) (ν.ae f) x (ν.isOk dp) ?_
  have e : (Sh.sqMap fun i => (ν.st i.1).toRingHom).comp (algebraMap 𝔣.Λ (Sh.StageRingProduct (TruncatedStageRing 𝔣.Λ))) = (algebraMap ν.Λ (Sh.StageRingProduct (TruncatedStageRing ν.Λ))).comp (algebraMap 𝔣.Λ _) :=
    RingHom.ext fun a => funext fun i => (ν.st i.1).commutes a
  exact (congrArg (fun f => ν.y.st.Same (𝔣.y.map f)) e).mpr (NumberedRoots.same_map ν.same _)

variable {B L : Type} [CommRing B] {f : OO ν.Λ →+* B} {r : Fin (Sh.codim (n + 1) S) → B}

theorem part_frame {z : L → 𝔣.Ops 𝔫} {e : List L →₀ B} (h : 𝔫.HasPart (Sh.lim ν.Λ) ν.y.st f r (e.mapDomain fun l => (l.map fun l => ν.push 𝔫 (z l)).prod) ⊥)
    [IsLocalRing Q] (γ : B →+* Q) (up : IsUnit (p : Q))
    (int : S.IsInterior fun a : S.Tor (n + 1) => ∏ i, (ν.y.st.map ((residue Q).comp ((γ.comp f).comp (Sh.lim _)))).δ i (a i))
    {x : _ →+* Q} (hx : ∀ a, x a = γ.comp f (ν.oo (Sh.lim 𝔣.Λ a))) : ∃ (ι : kosLine (γ ∘ r) (Sh.top (n + 1) 𝔫.K) ⟶ 𝔫.borelChartComplex ⊥ x 𝔣.y.st) (π : _ ⟶ _),
      ArtinAllFields.OperatorCalculus.Htpy (ι ≫ π) (𝟙 _) ∧ ArtinAllFields.OperatorCalculus.Htpy (π ≫ ι) (e.sum fun l c => γ c • (𝔫.sop ⊥ x 𝔣.y.st (l.map z).prod).asHom) := by
  obtain ⟨ι, π, a, b, -⟩ := h Q γ _ rfl up int ⊥ (.inl rfl)
  obtain ⟨c, ca⟩ := exists_homotopyEquiv_intertwining ν 𝔫 dp (γ.comp f) hx
  refine retract_of_homotopyEquiv c ?_ a b
  exact (carry_words exists_ringHom_eq_sop_asHom exists_ringHom_eq_sop_asHom ca z :)

variable [Algebra W₀ ν.Λ]

theorem IsKatz.push [IsScalarTower W₀ W ν.Λ] {a} {T : 𝔣.Ops 𝔫} (h : IsKatz 𝔣 𝒪 a T) : ∃ la, 𝔫.Approx (Sh.lim ν.Λ) (fun h : S.LevelClassGroup => if h / a.2 ∈ a.1 then 1 else 0) la ∧
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ν.push 𝔫 T i = 𝔫.katz (n + 1) S (𝔫.kr 𝒪) S la i := by
  obtain ⟨la, ap, e⟩ := h
  refine ⟨fun i => (ν.st i.1).toRingHom ∘ la i, ⟨fun i => ⟨(ap.cls i).1.comp _, fun _ _ => congrArg (ν.st i.1) ((ap.cls i).2 ..), by
    intros; exact congrArg (ν.st i.1) (by apply (ap.cls i).3 <;> assumption)⟩, fun a => (ν.ultrapowerMap_lim fun i => la i (a i)).symm.trans ?_⟩, e.mono fun i e => ?_⟩
  · rw [ap.lim, apply_ite ν.oo, ν.oo.map_one, ν.oo.map_zero]
  · have (c : W₀) : (ν.st i.1).toRingHom (algebraMap W₀ _ c) = algebraMap W₀ _ c := by
      have e : algebraMap 𝔣.Λ ν.Λ (algebraMap W₀ 𝔣.Λ c) = algebraMap W₀ ν.Λ c := by
        rw [IsScalarTower.algebraMap_apply W₀ W 𝔣.Λ, ← IsScalarTower.algebraMap_apply W 𝔣.Λ ν.Λ, ← IsScalarTower.algebraMap_apply]
      exact ((ν.st i.1).commutes (algebraMap W₀ 𝔣.Λ c)).trans (congrArg (algebraMap ν.Λ (TruncatedStageRing ν.Λ i.1)) e)
    rw [Purity₃.NumberedSplittingAlgebra.push, Sh.Num.push, e]
    exact (Oper.zeta_push (katz_std 𝒪 (InductionComplexes.frame_datum_valid_of_isDeep 𝔣 dp) i (ap.cls i)) subset_rfl _ subset_rfl).trans (congrArg (Oper.zeta _ _ _ · _) (funext₂ fun _ _ => this _))

theorem has_of_part {e val} (h : 𝔫.HasPart (Sh.lim ν.Λ) ν.y.st f r e val) (su : ∀ T ∈ e.support, T ∈ Submonoid.closure (𝔫.letters (n + 1) S 𝒪 (Sh.lim ν.Λ)))
    (γ : B →+* k) (z : ∀ i, γ (r i) = 0) (up : (p : k) ≠ 0)
    (int : S.IsInterior fun a : S.Tor (n + 1) => ∏ i, (ν.y.st.map ((residue k).comp ((γ.comp f).comp (Sh.lim _)))).δ i (a i))
    (g : 𝕋 (OO W) D.K n →+* k) (ov : ∀ a, γ.comp f (ν.oo a) = g (𝔣.ι a))
    (hk : ∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i, ∃ b, val (𝔫.hecke _ S _ v.1 i) b ∧ γ b = g ((uT _ _ n).rev v i)) :
    ∃ θ, 𝔣.Has (𝔣.ord 𝔫) g θ ∧ ∀ T U b, val U b → (∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ν.push 𝔫 T i = U i) → θ T = γ b := by
  obtain ⟨ι, π, a, b, vl⟩ := h k γ _ rfl up.isUnit int ⊥ (.inl rfl)
  obtain ⟨_, ⟨c, rfl⟩, ca⟩ := ν.exists_homotopyEquivalence_ord_scx dp 𝔫 (g := g) (f := γ.comp f) (RingHom.ext ov)
  obtain ⟨w, H⟩ := vector_of_homotopyEquiv (kos_vec (r := γ ∘ r) z).some c a b
  have key (T U b) (v : val U b) (e : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ν.push 𝔫 T i = U i) := H ((ca T).trans (c.hom ≫= operator_congr_of_eventually_eq (ν.ae _) e)) (vl U b v)
  refine ⟨fun T => w.val (𝔣.op _ g T), ⟨fun v m i T => ?_, w, fun _ => rfl⟩, fun T U b v e => (key T U b v e).1⟩
  obtain ⟨t, vt, eq⟩ := hk v m i
  simp only [ThetaCoefficients.op_mul, ← eq]
  refine (key _ _ t vt ?_).2 (sum_smul_mem_cent_of_htpy_comm (exists_ringHom_eq_sop_asHom (x := (γ.comp f).comp (Sh.lim _)) (y := ν.y.st)) γ su (letter_comm (ν.isOk dp) (ν.ae _) v.1 i) :) _
  exact Filter.eventually_curry_iff.2 (.of_forall fun _ => (𝔫.mem_lev S v.1).mono fun _ e => Sh.Oper.push_hecke _ subset_rfl (𝔫.isLev S _) (𝔫.isLev S _) _ (mt e.1 m) i)

end ArtinAllFields.EF.Sh.AutomorphicLocus
