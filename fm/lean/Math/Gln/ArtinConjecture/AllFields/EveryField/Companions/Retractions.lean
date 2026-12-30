import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionRepresentations.Components
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.XiRegularPoints.Basic
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.XiRegularPoints.DualRowsTransfer
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionTopology.Compactness
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.GrunwaldWangRetraction.DeepPrimeRetraction
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.ZeroSetClosed
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.NonzeroDense
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.ExistsNonzero
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.RadicalMonotone
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.ZeroSetClosedDeep
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.NonzeroDenseDeep
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.ExistsNonzeroDeep
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.ExistsNonzeroDeepReduction
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.HalfConditionMap
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.SpanResidueField
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped An
variable {x : MatRep F.G ν R}

instance : CompactSpace (Retr 𝒯 X T) := ArtinAllFieldsProofs.RetractionSpaceTopology.compact_retr
instance : T2Space (Retr 𝒯 X T) := ArtinAllFieldsProofs.RetractionSpaceTopology.t2
instance : CompactSpace (TameUnramifiedRetraction 𝒯 X S T) := ArtinAllFieldsProofs.RetractionSpaceTopology.compactSpace_tame_retraction_d_eq _ _ _
instance : CompactSpace (CyclotomicRetraction 𝒯 X S T) := ArtinAllFieldsProofs.RetractionSpaceTopology.compactSpace_retraction_d_eq _
instance {Q} : (mods X S Q).NeBot := Filter.neBot_iff.2 fun h => by
  obtain ⟨T₀, -, -, a⟩ := Filter.empty_mem_iff_bot.2 h S (ArtinAllFieldsProofs.RetractionSpaceTopology.deepLE_refl S)
  exact a T₀ .refl
theorem eventually_deepLE_mods {Q} : ∀ᶠ T in mods X S Q, S.DeepLE T :=
  fun S' d => ⟨S', d, .refl, fun _ v => ArtinAllFieldsProofs.RetractionSpaceTopology.deepLE_trans d (ArtinAllFieldsProofs.RetractionSpaceTopology.deepLE_of_vis_levels v)⟩
theorem Retr.isAt (r : Retr 𝒯 X T) : 𝒯.an.IsGlobalTwistAt T r.φ := ArtinAllFieldsProofs.RetractionComponentRepresentations.isAt r
theorem Retr.isRep (r : Retr 𝒯 X T) (h : Small T x) : (r.rep x).IsRep (𝕀 R 𝒯.G) T.set := ArtinAllFieldsProofs.RetractionComponentRepresentations.isRep r h
theorem Retr.cpt_here (r : Retr 𝒯 X T) : cpt (r.rep x) u = (locTw 𝒯.π (cpt x u)).map (Iwasawa.mapCoeff _ PowerSeries.C) := ArtinAllFieldsProofs.RetractionComponentRepresentations.cpt_here r
theorem Retr.cpt_away (r : Retr 𝒯 X T) {v} (h : v ≠ u) : cpt (r.rep x) v = (atInf x v).base _ := ArtinAllFieldsProofs.RetractionComponentRepresentations.cpt_away r h
theorem isPos_away (h : Small S x) (v : B.PrimesAboveP F.K) :
    AtEdge (𝕆.of R) (atInf x v) ∧ IsPos t (PowerSeries.C.comp (j.comp (CharacterCase.CharacterBoundary.unr u.K))) (𝕆.of R) (atInf x v) (away t j x v) := ArtinAllFieldsProofs.RetractionComponentRepresentations.isPos_away h v

theorem extendsLogCyclotomic_dee₂ (fld : IsFixedField F.G) : ExtendsLogCyclotomic 𝒯 S (logCyclotomicExtension 𝒯 S) := ArtinAllFieldsProofs.GrunwaldWangRetraction.extendsLogCyclotomic_dee
theorem eventually_mods_nonempty_uRetr₂ {Q} (fld : IsFixedField F.G) (fx : ∀ w ∈ X, w.IsFixed) (l : X ≤ S) (q : Q ≤ S) : ∀ᶠ T in mods X S Q, Nonempty (TameUnramifiedRetraction 𝒯 X S T) := ArtinAllFieldsProofs.GrunwaldWangRetraction.eventually_mods_nonempty_uRetr fx l q

section
variable {A A' : Type} [CommRing A] [CommRing A'] {f : Iwasawa (𝕆 R) 𝒯.G →+* A} {c : Half u × ν → Form u.K.fixingSubgroup ν A}

theorem Retr.map_xi (r : Retr 𝒯 X T) (a : A →+* A') : a (r.xi t j x f c) = r.xi t j x (a.comp f) fun i => (c i).map a := by
  have : IsCNL R⟦X⟧ := ({} : IsCNL (MvPowerSeries Unit R))
  have : IsCNL (𝕀 R 𝒯.G) := {}
  rw [Retr.xi, Retr.xi, MC.map_xi, ← RingHom.comp_assoc]
  refine congrArg (MC.xi _ _ _) (funext fun v => funext fun i => ?_)
  simp only [MC.Conds.map]
  by_cases e : v = u
  · subst e; simp
  · simp only [Function.update_of_ne e, MC.Conds.map, ArtinAllFieldsProofs.RetractionRegularForms.form_map_map, RingHom.comp_assoc]
theorem Retr.xi_change [IsLocalRing A] (r : Retr 𝒯 X T) (h : Small T x) (k : Regular (atU f) (locTw 𝒯.π (cpt x u)) fun g => padicIntHom p _ (fixingCyclotomicCharacter g))
    {c' : Half u × ν → Form u.K.fixingSubgroup ν A} (M : Matrix _ _ A)
    (e : ∀ i, (c' i).on (atU f) (locTw 𝒯.π (cpt x u)) = ∑ k, M i k • (c k).on (atU f) (locTw 𝒯.π (cpt x u))) : r.xi t j x f c' = M.det * r.xi t j x f c := by
  have : IsCNL R⟦X⟧ := ({} : IsCNL (MvPowerSeries Unit R))
  have : IsCNL (𝕀 R 𝒯.G) := {}
  have z : ∀ a, (f.comp (inc R 𝒯.G)) (Iwasawa.mapCoeff 𝒯.G PowerSeries.C a) = atU f a := by
    intro a
    simp only [atU, inc, RingHom.comp_apply]
    rw [Iwasawa.mapCoeff_mapCoeff]
    rfl
  have reg : IsReg B (f.comp (inc R 𝒯.G)) (r.rep x) := by
    intro v
    by_cases e : v = u
    · subst e
      rw [Retr.cpt_here]
      refine ArtinAllFieldsProofs.RetractionRegularForms.regular_congr (fun g => ?_) (fun g => ?_) k
      · ext a b; exact z _
      · rw [← map_padicIntHom₂ (Iwasawa.mapCoeff 𝒯.G PowerSeries.C), z]
    · rw [Retr.cpt_away r e]
      exact ArtinAllFieldsProofs.RetractionRegularForms.regular_base (isPos_away (t := t) (j := j) h v).1 _ (f.comp (algebraMap (𝕆 R) _))
        (RingHom.ext fun a => by simp [inc])
  rw [Retr.xi, Retr.xi, MC.xi_change (r.isRep h) h.tame reg (c := Function.update ((Companions₂.away t j x).map (f.comp (algebraMap _ _))) u c)
    (Function.update (fun _ => 1) u M) fun v i => ?_]
  · congr 1
    rw [Finset.prod_eq_single u] <;> simp +contextual
  · by_cases hv : v = u
    · subst hv
      simp only [Function.update_self]
      let ψ : 𝕀 R 𝒯.G →+* Iwasawa R 𝒯.G := Iwasawa.mapCoeff 𝒯.G PowerSeries.constantCoeff
      have ψC : ∀ a, ψ (Iwasawa.mapCoeff 𝒯.G PowerSeries.C a) = a := fun a => by
        simp only [ψ]
        rw [Iwasawa.mapCoeff_mapCoeff, show (PowerSeries.constantCoeff (R := R)).comp PowerSeries.C = RingHom.id R from RingHom.ext fun a => by simp, Iwasawa.mapCoeff_id]
      have : IsLocalHom ψ := IsLocalHom.of_surjective ψ fun a => ⟨_, ψC a⟩
      have cont : (locTw 𝒯.π (cpt x v)).Cont (Iwasawa R 𝒯.G) := by
        have h1 : (cpt (r.rep x) v).Cont (𝕀 R 𝒯.G) := fun a b => ((r.isRep h).cont a b).comp (B.loc F.K v.emb).continuous
        rw [Retr.cpt_here] at h1
        have h2 := h1.localHom ψ
        rwa [show ((locTw 𝒯.π (cpt x v)).map (Iwasawa.mapCoeff 𝒯.G PowerSeries.C)).map ψ = locTw 𝒯.π (cpt x v) from
          MonoidHom.ext fun g => Matrix.ext fun a b => ψC _] at h2
      have hp : (p : Iwasawa R 𝒯.G) ∈ maximalIdeal (Iwasawa R 𝒯.G) := by
        simpa using map_nonunit ψ (p : 𝕀 R 𝒯.G) (r.isRep h).p_mem
      rw [Retr.cpt_here]
      exact ArtinAllFieldsProofs.RetractionRegularForms.on_map hp cont (padicIntHom p _) k (Iwasawa.mapCoeff 𝒯.G PowerSeries.C) (RingHom.ext z) (e i)
    · simp [Function.update_of_ne hv, Matrix.one_apply, ite_smul]

variable (t j) (h : Good X S x) (k : IsHalf x f c)
include h k

theorem often_xi (fld : IsField A) (irr : Submodule.span A (Set.range (x.map (f.comp (algebraMap R _)))) = ⊤) :
    Most 𝒯 X S fun _ r => r.xi t j x f c ≠ 0 := by
  filter_upwards [ArtinAllFieldsProofs.RetractionZeroLocus.exists_nonzero_of t j h k fld irr (fun fl fx l q => eventually_mods_nonempty_uRetr₂ fl fx l q) (fun r hs => Retr.isRep r hs) (fun r => Retr.cpt_here r) (fun r => Retr.cpt_away r) (fun hs v => isPos_away hs v)] with T hT
  obtain ⟨dp, ne⟩ := hT
  exact residual_of_dense_open (ArtinAllFieldsProofs.RetractionZeroLocus.zero_closed_of (t := t) (j := j) (fun r hs => Retr.isRep r hs) (fun r => Retr.cpt_here r) (fun r => Retr.cpt_away r) (fun hs v => isPos_away hs v) h k fld dp).isOpen_compl (ArtinAllFieldsProofs.RetractionZeroLocus.nonzero_dense_of t j (fun r hs => Retr.isRep r hs) (fun r => Retr.cpt_here r) (fun r => Retr.cpt_away r) (fun hs v => isPos_away hs v) h k fld dp ne)

theorem often_xi' (fld : IsField A) (irr : Submodule.span A (Set.range (x.map (f.comp (algebraMap R _)))) = ⊤) :
    Often 𝒯 X S fun _ r => r.xi t j x f c ≠ 0 := by
  filter_upwards [ArtinAllFieldsProofs.RetractionZeroLocus.FamilySpecialization.exists_nonzero_d_retr t j h k fld irr (fun r hs => Retr.isRep r hs) (fun r => Retr.cpt_here r) (fun r => Retr.cpt_away r) (fun hs v => isPos_away hs v) (eventually_mods_nonempty_uRetr₂ (𝒯 := 𝒯) (Q := X) h.fld h.fixed h.le h.le)] with T hT
  obtain ⟨dp, ne⟩ := hT
  exact residual_of_dense_open (ArtinAllFieldsProofs.RetractionZeroLocus.zero_closed_d_of (t := t) (j := j) (fun r hs => Retr.isRep r hs) (fun r => Retr.cpt_here r) (fun r => Retr.cpt_away r) (fun hs v => isPos_away hs v) h k dp).isOpen_compl (ArtinAllFieldsProofs.RetractionZeroLocus.nonzero_dense_d_of t j (fun r hs => Retr.isRep r hs) (fun r => Retr.cpt_here r) (fun r => Retr.cpt_away r) (fun hs v => isPos_away hs v) h k fld dp ne)

theorem eventually_mem_radical_span_xi [IsLocalRing A] [IsNoetherianRing A] {y : A} (irr : ∀ a, y • a ∈ Submodule.span A (Set.range (x.map (f.comp (algebraMap R _))))) :
    ∀ᶠ T in mods X S S, y ∈ (Ideal.span (Set.range fun r : TameUnramifiedRetraction 𝒯 X S T => r.1.xi t j x f c)).radical := by
  classical
  let I : F.Lev → Ideal A := fun T => (Ideal.span (Set.range fun r : TameUnramifiedRetraction 𝒯 X S T => r.1.xi t j x f c)).radical
  show ∀ᶠ T in mods X S S, y ∈ I T
  intro S' hS'
  obtain ⟨J, ⟨T₀, ⟨dp₀, v₀, tk₀⟩, rfl⟩, mx⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian A A)
    {J : Ideal A | ∃ T, (S.DeepLE T ∧ MC.IsVisibleExtension X.set S.set S' T ∧ MC.tameKer X.set S.set T ≠ ⊤) ∧ J = I T}
    (by
      obtain ⟨T₁, d₁, v₁, k₁⟩ := MC.exists_deepLE_vis_tameKer_ne_top (X := X) (Q := S) (S := S') (T := S') (sup_le (h.le.trans hS'.le) hS'.le) (MC.Annihilation.deep_trans (MC.Annihilation.deepLE_of_isVisibleExtension (X := X.set) (Q := S.set) (Relation.ReflTransGen.refl : MC.IsVisibleExtension X.set S.set S' S')) (MC.Annihilation.deepLE_of_isVisibleExtension (X := X.set) (Q := S.set) (Relation.ReflTransGen.refl : MC.IsVisibleExtension X.set S.set S' S')))
      exact ⟨I T₁, T₁, ⟨MC.Annihilation.deep_trans hS' d₁, v₁, k₁⟩, rfl⟩)
  have step : ∀ T, MC.IsVisibleExtension X.set S.set T₀ T → I T = I T₀ := by
    intro T v
    have dT : S.DeepLE T := MC.Annihilation.deep_trans dp₀ (MC.Annihilation.deepLE_of_isVisibleExtension v)
    have tkT : MC.tameKer X.set S.set T ≠ ⊤ := fun e =>
      tk₀ (MC.Annihilation.tameKer_top.2 (le_bot_iff.1 ((MC.Annihilation.tm_le_tm_of_le (MC.Annihilation.deepLE_of_isVisibleExtension v).le).trans (MC.Annihilation.tameKer_top.1 e).le)))
    have le : I T₀ ≤ I T := Ideal.radical_le_radical_iff.2 (ArtinAllFieldsProofs.RetractionZeroLocus.radical_mono_t_of (t := t) (j := j) (fun r hs => Retr.isRep r hs) (fun r => Retr.cpt_here r) (fun r => Retr.cpt_away r) (fun hs v => isPos_away hs v) h k dp₀ tk₀ v)
    by_contra hne
    exact mx (I T) ⟨T, ⟨dT, v₀.trans v, tkT⟩, rfl⟩ (lt_of_le_of_ne le (Ne.symm hne))
  refine ⟨T₀, dp₀, v₀, fun T v => ?_⟩
  show y ∈ I T
  rw [step T v]
  by_contra hy
  have h1 : y ∉ sInf {P : Ideal A | Ideal.span (Set.range fun r : TameUnramifiedRetraction 𝒯 X S T₀ => r.1.xi t j x f c) ≤ P ∧ P.IsPrime} := by
    rwa [← Ideal.radical_eq_sInf]
  simp only [Ideal.mem_sInf, not_forall, Set.mem_ofPred_eq] at h1
  obtain ⟨P, ⟨hJP, hP⟩, hyP⟩ := h1
  let K' := FractionRing (A ⧸ P)
  let a : A →+* K' := (algebraMap (A ⧸ P) K').comp (Ideal.Quotient.mk P)
  have ha : ∀ z, a z = 0 ↔ z ∈ P := fun z => by
    simp only [a, RingHom.comp_apply]
    rw [map_eq_zero_iff _ (IsFractionRing.injective (A ⧸ P) K'), Ideal.Quotient.eq_zero_iff_mem]
  have irrK := ArtinAllFieldsProofs.RetractionZeroLocus.span_map irr a (mt (ha y).1 hyP)
  have hM := often_xi t j h (ArtinAllFieldsProofs.RetractionZeroLocus.half_map k a) (Field.toIsField K') irrK
  have hU := eventually_mods_nonempty_uRetr₂ (𝒯 := 𝒯) (Q := S) h.fld h.fixed h.le le_rfl
  obtain ⟨T₁, -, v₁, hT₁⟩ := (hM.and hU) T₀ dp₀
  obtain ⟨hres, hne⟩ := hT₁ T₁ Relation.ReflTransGen.refl
  have hb : BaireSpace (TameUnramifiedRetraction 𝒯 X S T₁) := inferInstance
  obtain ⟨r, hr⟩ := (dense_of_mem_residual hres).nonempty
  have hr' : (r.1.xi t j x (a.comp f) fun i => (c i).map a) ≠ 0 := hr
  rw [← Retr.map_xi] at hr'
  have hmem : r.1.xi t j x f c ∈ I T₀ := by
    rw [← step T₁ v₁]
    exact Ideal.le_radical (Ideal.subset_span ⟨r, rfl⟩)
  have : I T₀ ≤ P := by
    show (Ideal.span _).radical ≤ P
    exact (Ideal.radical_mono hJP).trans (le_of_eq hP.radical)
  exact hr' ((ha _).2 (this hmem))
end

end ArtinAllFields.EF.Companions₂
