import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.TransportLemmas.MatrixCoefficientClass
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.Main
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.PrincipalSeriesTriangle
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.RankInduction₂.Ex.TransportLemmas
open CategoryTheory Function Sh UnipotentRadical₂ CochainComplex
open ArtinAllFields.OperatorCalculus (tens)
open scoped CyclicPatchedModules
variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {D : Sh.Num F} {S : F.Lev} {A A' K : Type} {Ω : Type*} [Monoid Ω] [CommRing A] [CommRing A'] [Field K]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {x : StageRingProduct R →+* A} {y z : Datum N (StageRingProduct R) S} {B B' : Sh.Blk N M D.K} (O O' : Ω → D.Ops N S R) {P α C₀ C : Tower M D.K R}

variable (x y) in
abbrev cx (V : Tower N D.K R) : OrdinaryComplexParts A Ω := functorOrdinaryComplex (patchedChartComplex D x y) (fun T => opW D x y (O T)) V

theorem isCone_cx_map {U V Z : Tower N D.K R} (g : U ⟶ V) (d : Z ≅ fun i => mappingCone (g i)) :
    IsCone (functorOrdinaryComplex (D.cx S x ⊥) (fun T => (D.op x ⊥ (O T)).app) U) (functorOrdinaryComplex (D.cx S x ⊥) (fun T => (D.op x ⊥ (O T)).app) Z) ((D.cx S x ⊥).map g) := by
  obtain ⟨e, -, h⟩ := patch_cone D.X (D.lev S) x (fun i => idRel N _ (D.lev S i.2)) ⊥ g
  exact .of ((D.cx S x ⊥).mapIso d) e (fun T => ((D.op x ⊥ (O T)).naturality d.hom).symm) (fun T => (D.op x ⊥ (O T)).naturality g) fun T => h (O T)

theorem perf_iso {X Y : ArtinAllFields.OperatorCalculus.Cx A} {u} (e : X ≅ Y) (h : Perf u Y) : Perf u X :=
  h.imp fun _ h => h.retract (f := e.inv) (g := e.hom) (k := 0) ⟨.ofEq (by simp)⟩

theorem op_mul (a b : D.Ops N S R) : D.op x ⊥ (a * b) = D.op x ⊥ a * D.op x ⊥ b := patchOp_mul ..
theorem isSm_blkWild (i k) : IsSmoothRep (((D.blkWild y B).obj P i).X k) := isSmoothRep_ind _ _
theorem isSm_ordWild (i k) : IsSmoothRep ((D.ordWild y i).X k) := by
  obtain rfl | n := eq_or_ne k 0
  exacts [isSmoothRep_ind _ _, fun _ => .of_forall fun _ => (An.KosBC.subsingleton _ n).elim ..]

theorem blk_cone (k : α ⟶ C) : Nonempty ((D.blkWild y B).obj (fun i => mappingCone (k i)) ≅ fun i => mappingCone ((D.blkWild y B).map k i)) :=
  ⟨Pi.isoMk fun i => mappingCone.mapHomologicalComplexIso (k i) (par D.X (ArtinAllFields.Cx.wild p _) (D.stageCharacter₂ y i) B)⟩

seal Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.blkWild Sh.Num.ordWild ArtinAllFields.OperatorCalculus.tens IsCone CyclicPatchedModules.Null CyclicPatchedModules.IsChainMapMod CyclicPatchedModules.comp CyclicPatchedModules.mat UnipotentRadical₂.IsTransform₂
set_option maxHeartbeats 1000000

theorem chain [IsNoetherianRing A] (ok : y.Ok) (ok' : z.Ok) (sh : D.sharp z = D.sharp y) (ae : FactorsThroughGerm x) (hB : Halves p B B') (sw : IsSwap p B B' (wildIdeleCharacter D y) (wildIdeleCharacter D z))
    {𝔭 : Ideal A} [𝔭.IsPrime] (mem : (p : A) ∈ 𝔭) (clear : ∀ v ∈ B.V, ∀ I, NotBig I → ∃ᶠ a in nhds 1, x (UnipotentRadical₂.gap B (wildIdeleCharacter D y) v I a) ∉ 𝔭) {ψ : A →+* A'} (up : IsUnit (p : A'))
    (hψ : ∀ a ∉ 𝔭, IsUnit (ψ a)) {f : A' →+* K} {w} (w0 : f (ψ (x w)) = 0) (ps : IsPs D B.V P) (tP : IsTower B.V P) (e₁ : (D.blkWild y B).obj P ≅ D.ordWild y)
    (e₂ : (D.blkWild z B').obj P ≅ D.ordWild z) (test : [α, C₀, C].Forall fun π => Sh.IsTest p B.V π ∧ ∃ c, IsSlope p B.V (p ^ c) π)
    (q : ∃ c : ℕ, ∀ i, ∃ q : α i ⟶ P i, IsIsogenyQuasiIsoUpToScalar ((p : R i.1) ^ c) q) (k : ∀ i, α i ⟶ C₀ i)
    (red : ∀ i, ∃ V, Nonempty (ComplexBaseChangeData (Ideal.Quotient.mk (.span {w i})) (C₀ i) V) ∧ Nonempty (ComplexBaseChangeData (Ideal.Quotient.mk (.span {w i})) (C i) V))
    {c : ℕ} (hc : radDim p B = c) {γ} (hγ : IsTransform₂ D x y (V := D.ordWild y) (W := D.ordWild z) c γ) (hom : ∀ a b, O' (a * b) = O' a * O' b)
    {𝔐 : Submonoid Ω} {𝔑 : Set Ω} (sub : ∀ T ∈ 𝔐, T ∈ 𝔑) (same : ∀ T ∈ 𝔑, D.op x ⊥ (O' T) = D.op x ⊥ (O T)) {θ : Ω → K} (mul : ∀ T ∈ 𝔐, ∀ T' ∈ 𝔐, θ (T * T') = θ T * θ T') {j}
    (sees : (cx x y O (D.ordWild y)).SeesAt (cx x y O' (D.ordWild z)) 𝔐 (f.comp ψ) θ j c γ)
    (ab : ((cx x y O' ((D.blkWild z B').obj fun i => mappingCone (k i))).bc (f.comp ψ)).Absent 𝔐 θ) {X X' : OrdinaryComplexParts A' Ω}
    (hX : X.Eqv ((cx x y O ((D.blkWild y B).obj C)).bc ψ)) (hX' : X'.Eqv ((cx x y O' ((D.blkWild z B').obj C)).bc ψ)) :
    ∃ Y Y' t, X.Eqv Y ∧ X'.Eqv Y' ∧ Y.IsTr Y' 𝔑 c t ∧ Y.SeesAt Y' 𝔐 f θ j c t := by
  subst hc
  obtain ⟨Q, r, s, hr, hs⟩ : ∃ (Q : Tower M D.K R) (r : C₀ ⟶ Q) (s : C ⟶ Q), IsRed D (.span {w}) r ∧ IsRed D (.span {w}) s := by
    choose V a b using red
    choose Q q h using fun i => exists_red Ideal.Quotient.mk_surjective (V i)
    have e (i) : RingHom.ker (Ideal.Quotient.mk (.span {w i})) = (Ideal.span {w}).map (Pi.evalRingHom _ i) := by rw [Ideal.mk_ker, Ideal.map_span, Set.image_singleton]; rfl
    exact ⟨Q, fun i => q i _ (a i), fun i => q i _ (b i), fun i n => e i ▸ h i _ (a i) n, fun i n => e i ▸ h i _ (b i) n⟩
  obtain ⟨π, rfl, rfl, rfl, rfl, rfl⟩ : ∃ π : Fin 5 → _, π 0 = P ∧ π 1 = α ∧ π 2 = C₀ ∧ π 3 = Q ∧ π 4 = C := ⟨![P, α, C₀, Q, C], rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨t₁, t₂, t₄⟩ := test
  have p₁ {u V} (h : D.IsFin y u V) : Perf (p : A) ((patchedChartComplex D x y).obj V) := h.perf ok ae (.inl rfl)
  have p₂ {u V} (h : D.IsFin z u V) : Perf (p : A) ((patchedChartComplex D x y).obj V) := by have := h.perf ok' ae (.inl rfl); rwa [sh] at this
  have one (π : Tower M D.K R) : IsRed D (.span {0}) (𝟙 π) := fun i n => ⟨surjective_id, LinearMap.ker_id.trans (by simp)⟩
  have nd {w} {π π' : Tower M D.K R} {q : π ⟶ π'} (h : IsRed D (.span {w}) q) : (Sh.IsTest p B.V π ∧ ∃ c, IsSlope p B.V (p ^ c) π) → IsNode D x y y z B B' w π' :=
    fun ⟨t, c, s⟩ => ⟨π, q, h, .inl t, p₁ (.blk B π c hB.le (t.isTower D) s), p₂ (.blk B' π c (hB.same ▸ hB.le) (hB.same ▸ t.isTower D) (hB.same ▸ s))⟩
  have node : ∀ a, IsNode D x y y z B B' (if a = 3 then w else 0) (π a) := fun
    | 0 => ⟨_, _, one _, .inr ps, perf_iso ((patchedChartComplex D x y).mapIso e₁) (p₁ .ord), perf_iso ((patchedChartComplex D x y).mapIso e₂) (p₂ .ord)⟩
    | 1 => nd (one _) t₁ | 2 => nd (one _) t₂ | 3 => nd hs t₄ | 4 => nd (one _) t₄
  have T := (isT_map (x := x) ok isSm_blkWild e₂.inv).comp ok (hγ.comp ok (isT_map ok isSm_ordWild e₁.hom))
  rw [Nat.zero_add, Nat.add_zero, Nat.cast_zero] at T
  rw [← map_natCast ψ] at up
  obtain ⟨t, ch, int, sq, t0⟩ := UnipotentRadical₂.transport ok ok ok' hB sw mem clear up hψ node ps T
  have tr : ((cx x y O ((D.blkWild y B).obj (π 4))).bc ψ).IsTr ((cx x y O' ((D.blkWild z B').obj (π 4))).bc ψ) 𝔑 (radDim p B) (t 4) :=
    ⟨ch 4, fun T m => by dsimp only [opW]; rw [same T m]; exact int 4 (O T)⟩
  obtain ⟨i, e, h⟩ := ((OrdinaryComplexParts.seesAt_comp ψ f).2 sees).ex
  refine ⟨_, _, t 4, hX, hX', tr, OrdinaryComplexParts.IsTr.bc ⟨tr.ch, fun T m => tr.inter T (sub T m)⟩ f, i, e, ?_⟩
  choose n q hq using q
  obtain ⟨m, -, iso⟩ := D.blockComplex_isogeny ok ae (.inl rfl) hB.le (t₁.1.isTower D) tP (f := q) (u := p ^ n) (.of_forall hq)
  have := @diagram A A' K Ω _ _ _ i j _ _ 𝔐 θ f ψ _ _ _ _ (patchedChartComplex D x y) (fun T => opW D x y (O' T)) (fun _ _ => (D.op x ⊥ _).naturality _)
    (fun a b V => by rw [opW, hom, op_mul]; rfl) mul (D.blkWild y B) (D.blkWild z B') π _ _ ((D.blkWild z B').obj fun i => mappingCone (k i)) e₁ e₂ γ t ch
    (fun a b g n => sq a b g (by rw [if_neg n]; exact dvd_zero _)) t0 _ (by rw [map_pow, map_pow, map_pow, map_natCast x]; exact (up.pow _).pow _) q iso k
    (isCone_cx_map O' _ ((D.sharp y).mapIso (blk_cone k).some ≪≫ (InductionComplexes.sharp_cone D y _).some)) ab
  exact this (Ideal.map_le_iff_le_comap.2 ((Ideal.span_singleton_le_iff_mem _).2 w0)) r
    ((hr.blk ok' (hB.same ▸ hB.le) fun i k => ((t₂.1.isTower D).2 i k).smooth).patch x ok (Submodule.fg_span_singleton w) isSm_blkWild) s
    ((hs.blk ok hB.le fun i k => ((t₄.1.isTower D).2 i k).smooth).patch x ok (Submodule.fg_span_singleton w) isSm_blkWild) e h

end ArtinAllFields.EF.RankInduction₂.Ex.TransportLemmas
