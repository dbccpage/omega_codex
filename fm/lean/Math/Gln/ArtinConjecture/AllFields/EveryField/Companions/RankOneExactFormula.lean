import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.Companions.TwistedExactFormula
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.ExplicitUnit.FormulaExistence
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Integers
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {D : Setting p} {A : D.Cls} {S : D.K.Lev} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] {𝔣 : RankInduction₂.Frame W (2 * D.b) S} {𝔫 : Sh.Num D.K} {𝔨 : GlobalChoices₂ D.B} {u : D.B.PrimesAboveP D.K.K} {C : CompleteFieldOverPadicComplex p}
open scoped An
open Pat (OO)
open LocalAtP (PlainUniversalRingEmpty plainDataHom uP)
variable [Big D W] {R : Type} [CommRing R] [IsCNL R] [IsDomain R] [CharZero R] [PComplete p R] [Algebra (OO W) R] [Algebra (Z2 p) R]

theorem exact_one (𝔬 : FieldChoices 𝔨 𝔫) (z2 : ∀ z : Z2 p, algebraMap _ R z = MC.const W R (algebraMap (L.Op.Witt p) W (algebraMap _ _ z)))
    {χ : D.K.G →* Rˣ} (h : Small (𝔬.X ⊔ S) (.ofChar χ)) {Θ : Sys D.K R}
    (one : ∀ (c : ThetaCoefficientIndex D.K) c', 𝔬.X ⊔ S ≤ c.S → c.Terms c' → c.of (fun T => tw (T.desc χ)⁻¹ (Θ T)) = algebraMap _ R (Pat.ultraLimitHom W fun i => (c' i.2).of (𝔬.one W)))
    {𝒯 : Torus u.K} {δ : 𝒯.G →* (𝕆 R)ˣ} (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (D.B.loc D.K.K u.emb g))) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (D.B.loc D.K.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k)) :
    let j := (MC.const W R).comp (Big.j u)
    ∃ (c : Half u × Unit → _) (β : _), IsExact 𝔨.s (baseCoefficientHom j) (𝔬.M u) δ k c β ∧ ∀ T, (𝔬.X ⊔ S).DeepLE T → ∀ r : Retr 𝒯 𝔬.X T,
      Nonempty (𝒯.an.Ext (𝔬.M u) 𝔨.s (An.ref R ![k]) (Iwasawa.push _ r.φ (Θ T))) ∧
      ∃ e : (Iwasawa (𝕆 R) 𝒯.G)ˣ, r.edge 𝔨.s (𝔬.M u) ![k] (Θ T) = e • (β * r.xi 𝔨.s j (.ofChar χ) (algebraMap _ _) c) := by
  let : Algebra (Z2 p) W := ((algebraMap (L.Op.Witt p) W).comp (algebraMap _ _)).toAlgebra
  obtain ⟨𝔤⟩ := ExplicitLocalUnit.nonempty_formula 𝔬 W (fun _ => Fits.e_witt _) fun v => ⟨Big.j v, Big.e_j v⟩
  have loc {O : Type} [CommRing O] [IsScal p O] (f : O →+* R) : IsLocalHom f := ⟨fun a un => by_contra fun m => by
    have := IsScal.isDomain (O := O); have := IsScal.isDVR (O := O); have := IsScal.charZero (O := O)
    obtain ⟨n, d⟩ := Ints.dvd_pow (a := (p : O)) (b := a) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) m
    exact PComplete.mem_maximalIdeal p R (isUnit_of_dvd_unit (by simpa using map_dvd f d) (un.pow n))⟩
  have := loc (MC.const W R)
  have := loc (algebraMap (OO W) R)
  have up (O : Type) [CommRing O] [IsCNL O] : IsLocalHom (UltraRing.mk.comp (Pi.constRingHom ℕ O)) := inferInstanceAs (IsLocalHom (algebraMap O (UltraRing O)))
  have : IsLocalHom ((algebraMap (OO W) R).comp (UltraRing.mk.comp (Pi.constRingHom ℕ (UltraRing W)))) := ⟨fun a un => (up _).1 a (this.1 _ un)⟩
  obtain ⟨c, β, ex, H⟩ := 𝔤.exact (f := MC.const W R) 𝒯 ((algebraMap (OO W) R).comp (UltraRing.mk.comp (Pi.constRingHom ℕ (UltraRing W)))) rfl (fun z => (z2 z).symm) (Big.e_j u)
  obtain ⟨δ, rfl, e⟩ := TwistedExactFormula.exists_down (χ := χ.comp (D.B.loc D.K.K u.emb).toMonoidHom) hδ
  replace e : ∀ g, δ (𝒯.π g) = χ (D.B.loc D.K.K u.emb g) := e
  obtain ⟨c, β, ex, K⟩ := TwistedExactFormula.exists_twist (δ := δ) (𝒯.onto.forall.2 fun g => by rw [e]; simpa using h.one (D.B.loc D.K.K u.emb g) () ()) (TwistedExactFormula.twistFun_ref_zero_eq_ref fun s z => by rw [e]; exact wt s z) ex
  exact ⟨c, β, ex, fun T le r => K r _ _ (H χ Θ δ T r (le_sup_left.trans le.1) (h.mono le.1) e fun a a' s t => one a a' (s ▸ le.1) t)⟩

end ArtinAllFields.EF.Companions₂
