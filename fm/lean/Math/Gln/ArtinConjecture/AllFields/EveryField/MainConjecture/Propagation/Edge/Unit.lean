import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Product
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ProductFormula.Units
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Constituents
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints.Basic
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Core.Point
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Edge.Map
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble.CA IsLocalRing RankInduction₂ RankInduction₂.Purity₃ Filter
open Gal (wildLev)
open Pat (OO)
open ArtinSoluble (PComplete)
open ArtinSoluble.L.Op (Witt)
variable {p n : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] [CommRing R] [IsCNL R] [PComplete p R]
  {D : Setting p} {A : D.Cls} {S T : D.K.Lev} {𝔱 : ComplexChoices W D} {𝔶 : Ideal (𝒰 (OO W) D.K n)} {𝔨 : GlobalChoices₂ D.B}

def FieldChoices.edgeUnit {𝔫 : Sh.Num D.K} (𝔬 : FieldChoices 𝔨 𝔫) (f : Witt p →+* R) [IsLocalHom f] (a b : ℕ) (P : Par D.K n R) : Bool → 𝔸 R (wildLev D.K).H
  | false => 𝔬.unit f a b (determinantAboveP (P.sub 0 a)) (determinantAboveP (P.sub (a + 1) b))
  | true => 𝔬.unit f b a (determinantAboveP (P.sub (a + 1) b))⁻¹ (determinantAboveP (P.sub 0 a))⁻¹

namespace MainConjecturePropagation.EdgeProductFormula
variable {𝔷 : ZetaOperatorFamily 𝔱}

def IsKap (u : 𝔷.Units n S) (a b : ℕ) : Prop := ∀ j d, ∃ c : (Witt p)ˣ, ∀ (R : Type) [CommRing R] [IsCNL R] [PComplete p R] [Algebra (OO W) R] (f : Witt p →+* R) [IsLocalHom f]
  (s : 𝒰 (OO W) D.K n →ₐ[OO W] R) (g : OO (𝔱.fr n S).Λ →+* R) [IsLocalHom g], f = (const W R).comp (algebraMap _ _) → IsLocalHom s → Cond.all _ n {} S ≤ RingHom.ker s →
  (∀ z, g z = s (data _ _ n ((𝔱.fr n S).ι z))) → ∀ T,
  glob (wildLev D.K) T (measureRingMap g (u (some j, d)).1) = f c • glob (wildLev D.K) T ((𝔷.𝔬 j).edgeUnit f a b ((uS (OO W) D.K n).map s).toPar d)

section
open FaceLemmas.LetterRule
open scoped FaceLemmas

theorem unit_lim {r a b} {𝔫 : Sh.Num D.K} {𝔬 : FieldChoices 𝔨 𝔫} {μ : 𝔸 (WittPowerSeries W r) _} {P} (h : IsUnitAt 𝔬 a b μ P) (g : WittPowerSeries W r →+* R) [IsLocalHom g] (f : Witt p →+* R) [IsLocalHom f]
    (wi : ∀ w, g (algebraMap _ _ w) = f w) (ω₁ ω₂ : (wildLev D.K).H →* Rˣ) (s₁ : ∀ x, residue R (ω₁ x) = 1) (s₂ : ∀ x, residue R (ω₂ x) = 1)
    (H : ∀ (C : Type) [CommRing C] (q : R →+* C), P C (q.comp g) (fun z => q (ω₁ (𝔫.toH _ z))) fun z => q (ω₂ (𝔫.toH _ z))) :
    glob (wildLev D.K) T (measureRingMap g μ) = glob (wildLev D.K) T (𝔬.unit f a b ω₁ ω₂) := by
  refine CoreGluing.ext_co fun U x k => sub_eq_zero.1 <| (Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) Ideal.IsPrime.ne_top').le <| Ideal.mem_iInf.2 fun e => ?_
  obtain ⟨C, _, _, _, q, _, le⟩ : ∃ (C : Type) (_ : CommRing C) (_ : IsCNL C) (_ : IsArtinianRing C) (q : R →+* C), IsLocalHom q ∧ RingHom.ker q ≤ maximalIdeal R ^ e := by
    let I := maximalIdeal R ^ (e + 1)
    have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (Ideal.pow_le_self e.succ_ne_zero))
    have su := Ideal.Quotient.mk_surjective (I := I)
    have := IsLocalRing.of_surjective' _ su
    have : IsArtinianRing (R ⧸ I) := (isArtinianRing_iff_isNilpotent_maximalIdeal _).2
      ⟨e + 1, by rw [← map_maximalIdeal_of_surjective _ su, ← Ideal.map_pow]; exact Ideal.map_quotient_self I⟩
    exact ⟨R ⧸ I, _, {}, this, _, .of_surjective _ su, Ideal.mk_ker.trans_le (Ideal.pow_le_pow_right e.le_succ)⟩
  have : PComplete p C := .of_mem (maximalIdeal C) (map_natCast q p ▸ map_nonunit q _ (PComplete.mem_maximalIdeal p R))
  have sm {a} (h : residue R a = 1) : q a - 1 ∈ maximalIdeal C := by have := map_nonunit q (a - 1) (Ideal.Quotient.eq.1 h); rwa [map_sub, map_one] at this
  have := h C (q.comp g) (q.comp f) ((Units.map q.toMonoidHom).comp ω₁) ((Units.map q.toMonoidHom).comp ω₂) (fun w => congrArg q (wi w)) (fun x => ⟨sm (s₁ x), sm (s₂ x)⟩) (H C q) T U x k
  rw [← measureRingMap_unit 𝔬 q (f := f) rfl a b (χ₁ := (Units.map q.toMonoidHom).comp ω₁) (χ₂ := (Units.map q.toMonoidHom).comp ω₂) s₁ s₂ (fun _ => rfl) fun _ => rfl, ← MC.CoreGluing.MemberSystems.amap_glob_comm, FaceLemmas.MeasureRelations.coeff_measureMap_apply] at this
  rw [← MC.CoreGluing.MemberSystems.amap_glob_comm, FaceLemmas.MeasureRelations.coeff_measureMap_apply]
  exact le ((RingHom.sub_mem_ker_iff q).2 this)

theorem determinantAboveP_spec (𝔫 : Sh.Num D.K) {Λ : Type} [CommRing Λ] [IsLocalRing Λ] (δ : Fin (n + 1) → S.H →* Λˣ) (sm : ∀ i x, (δ i x).1 - 1 ∈ maximalIdeal Λ) (g : Λ →+* R) [IsLocalHom g]
    (P : Par D.K n R) (h : ∀ (v : WildPrime D.K) (a : Gal.Dec v.1) i, g (δ i (S.loc v.1.place a.1)) = P.δ v a i) (c k) :
    (∀ x, residue R (determinantAboveP (P.sub c k) x) = 1) ∧ ∀ z, g (∏ i : Fin (k + 1), (δ (sh c i) (𝔫.toH S z)).1) = determinantAboveP (P.sub c k) (𝔫.toH _ z) := by
  obtain ⟨ω, e⟩ : ∃ ω : (wildLev D.K).H →* Rˣ, ∀ x, ω x = g (∏ i : Fin (k + 1), (δ (sh c i) ((wildLev D.K).mapH S le_rfl x)).1) :=
    ⟨(Units.map g.toMonoidHom).comp ((∏ i : Fin (k + 1), δ (sh c i)).comp ((wildLev D.K).mapH S le_rfl).toMonoidHom), by simp⟩
  rw [determinantAboveP_eq (ω := ω) fun v a => by rw [e, map_prod, Fld.Lev.levelNormHom_loc (S' := wildLev D.K) (hw := v.2) (ha := a.1.2)]; exact Finset.prod_congr rfl fun i _ => h ..]
  refine ⟨fun x => ?_, fun z => ?_⟩
  · rw [e, ← ResidueField.map_residue, map_prod, Finset.prod_eq_one fun i _ => by exact Ideal.Quotient.eq.2 (sm _ _), map_one]
  · simp only [e, Sh.FixedFieldPlaces.wildPartLimit_apply, 𝔫.map_lim_eq_lim_part, ArtinAllFields.Cx.part_part, Set.inter_eq_right.2 (𝔫.isLev _ _).wild, Set.inter_eq_left.2 (𝔫.isLev _ _).wild]

theorem glob_const {Λ B : Type} [CommRing Λ] [IsCNL Λ] [CommRing B] [IsCNL B] (d : Λ →+* B) [IsLocalHom d] (g : B →+* R) [IsLocalHom g] (c : B) (μ) :
    glob (wildLev D.K) T (measureRingMap g (algebraMap B _ c * measureRingMap d μ)) = g c • glob (wildLev D.K) T (measureRingMap (g.comp d) μ) := by
  rw [show measureRingMap g (algebraMap B _ c * measureRingMap d μ) = algebraMap R (𝕆 R) (g c) • measureRingMap (g.comp d) μ by
    rw [map_mul, MC.CoreGluing.MemberSystems.measureRingMap_measureRingMap, Algebra.smul_def, IsScalarTower.algebraMap_apply B (𝕆 B) (𝔸 B _), ← BoundaryRing₂.mapAlg]; congr 1; simp [measureRingMap]]
  exact (map_smul (ArtinSoluble.Iwasawa.push (𝕆 R) _) _ _).trans (algebraMap_smul ..)

theorem isKap {u : 𝔷.Units n S} {a b} (h : FaceLemmas.IsConstantTimesMeasure a b u) : IsKap u a b := fun j d => (h j d).imp fun c ⟨μ, e, H⟩ R _ _ _ _ f _ s g _ hf _ le hg T => by
  have wi (w) : g.comp (diag (𝔱.fr n S)) (algebraMap _ _ w) = f w := by
    rw [hf, MvPowerSeries.algebraMap_apply]
    exact (hg _).trans ((congrArg (s.comp (data _ _ n)) ((𝔱.fr n S).scalar fun _ => algebraMap _ W w)).trans (AlgHom.commutes ..))
  have X (c) : data (OO W) D.K n (Ser.X _ (.par c)) = (uS (OO W) D.K n).toPar.co c := InnerPoints.data_X (.par c)
  have w0 : g.comp (diag (𝔱.fr n S)) (.X (𝔱.fr n S).w) = 0 := (hg _).trans <| (congrArg (s.comp (data _ _ n)) ((𝔱.fr n S).ι_X _)).trans <| by
    rw [(𝔱.fr n S).var_w, AlgHom.comp_apply, X]; exact le (ProductFormula₂.w_mem _ S)
  have sp := determinantAboveP_spec 𝔱.𝔫 _ (𝔱.fr n S).small.δ (g.comp (diag (𝔱.fr n S))) ((uS (OO W) D.K n).map s).toPar fun v a i => (hg _).trans <|
    ((RingHom.sub_mem_ker_iff (s.comp (data _ _ n))).1 (le (TowerConstituents.rel₀_le ((𝔱.fr n S).δ v a i)))).trans <| congrArg s <|
      show data (OO W) D.K n (1 + Ser.X _ (.par (.δ v a i))) = (uS (OO W) D.K n).δ v a i by rw [map_add, map_one, X]; exact add_sub_cancel ..
  generalize ((uS (OO W) D.K n).map s).toPar = P at sp ⊢
  refine (congrArg (fun x => glob (wildLev D.K) T (measureRingMap g x)) e).trans ((glob_const _ g _ μ).trans (congrArg₂ (· • ·) (wi c) ?_))
  cases d
  · exact unit_lim H _ f wi _ _ (sp _ _).1 (sp _ _).1 fun C _ q => ⟨(congrArg q w0).trans q.map_zero, fun z => congrArg q ((sp _ _).2 z), fun z => congrArg q ((sp _ _).2 z)⟩
  · have inv (ω : (wildLev D.K).H →* Rˣ) (z) : (ω (𝔱.𝔫.toH _ z)).1 = ω⁻¹ (𝔱.𝔫.toH _ z⁻¹) := by rw [MonoidHom.inv_apply, map_inv, map_inv, inv_inv]
    have sm (c k x) : residue R ((determinantAboveP (P.sub c k))⁻¹ x) = 1 := by rw [MonoidHom.inv_apply, ← map_inv, (sp c k).1]
    exact unit_lim H _ f wi _ _ (sm _ _) (sm _ _) fun C _ q =>
      ⟨(congrArg q w0).trans q.map_zero, fun z => congrArg q (((sp _ _).2 z).trans (inv ..)), fun z => congrArg q (((sp _ _).2 z).trans (inv ..))⟩
end

theorem std (Z) : ({ zero := Z } : Cond D.K).Std n (n + 1) := ⟨fun _ i h => (if_neg (by omega)).symm, nofun⟩

def Holds (u : 𝔷.Units n S) (C : Cut n) (𝔶 : Ideal (𝒰 (OO W) D.K n)) : Prop := ∀ (k : Type) [Field k] (s : _ →+* k), RingHom.ker s = Cond.locus { zero := {C.edge} } 𝔶 S →
  ZetaOperatorFamily.Times u (s.comp (C.data₃ (OO W) D.K).toRingHom) ((𝔷.zetaAlphabet false S).val (summand 𝔶 C.c C.k) (s.comp (C.constituentSubMap (OO W) D.K).toRingHom))
    ((𝔷.zetaAlphabet false S).val (summand 𝔶 C.c' C.k') (s.comp (C.other (OO W) D.K).toRingHom)) ((𝔷.zetaAlphabet false S).val 𝔶 s)

variable (𝔷) in
theorem exists_kap {a b : ℕ} (e : a + b + 1 = n) (y : ∀ c k, c + k ≤ n → SimpleBase A (summand 𝔶 c k)) (y' : SimpleBase A 𝔶) :
    ∀ᶠ S in high A, ∃ u : 𝔷.Units n S, IsKap u a b ∧ Holds u ⟨a, b, true, e⟩ 𝔶 := by
  obtain rfl : a + 1 + b = n := by omega
  filter_upwards [ProductFormula₂.high_holds ⟨a, b, true, e⟩ 𝔷 y, ProductFormula₂.high_ready 𝔱 y'] with S H ⟨dp, r⟩
  obtain ⟨u, nm, -, k⟩ := FaceLemmas.exists_units' 𝔷 dp r.large a b 0 true
  exact ⟨u true, isKap (nm _), fun K _ s ker => H _ 0 true (FaceLemmas.FactorLetters.hasFace (C := ⟨a, b, true, e⟩) dp rfl rfl (k true).2) K s
    (by rw [ker]; exact { r.unob.nice (r.unob.at_of_std (std {a})) with ge := le_rfl }) false⟩

end ArtinAllFields.EF.MC.MainConjecturePropagation.EdgeProductFormula
