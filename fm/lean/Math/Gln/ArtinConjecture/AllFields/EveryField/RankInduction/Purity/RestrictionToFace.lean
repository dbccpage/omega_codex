import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.KatzMeasure.BlockPoint
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Product
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} {u : 𝔷.Units n S} {r : Bool}

theorem KatzMeasure.cast_rank {B : Type} [CommRing B] [ArtinSoluble.CA.IsCNL B] [ArtinSoluble.PComplete p B] {k : ℕ} (e : k = n) {ρ : ArtinSoluble.MatRep D.K.G (Fin k) B} {χ X}
    {μ ζ : ∀ T : D.K.Lev, ArtinSoluble.Iwasawa B (BlockStep₂.ClassGroupModTorsion T)} (a : BlockStep₂.IsPair S ρ χ) (b : ∃ g, BlockStep₂.IsReg S ρ χ g) (c : BlockStep₂.Simple S ρ χ X)
    (d : ∀ T, BlockStep₂.IsDeepModulus S T → Associated (μ T) (BlockStep₂.xi T ρ * ζ T)) : ∃ ρ : ArtinSoluble.MatRep D.K.G (Fin n) B, BlockStep₂.IsPair S ρ χ ∧ (∃ g, BlockStep₂.IsReg S ρ χ g) ∧ BlockStep₂.Simple S ρ χ X ∧
      ∀ T, BlockStep₂.IsDeepModulus S T → Associated (μ T) (BlockStep₂.xi T ρ * ζ T) := by
  subst e; exact ⟨ρ, a, b, c, d⟩

set_option maxHeartbeats 400000 in
variable (𝔷) in
theorem ZetaOperatorFamily.toFace (e : C.k' = 0) (y : ∀ c k, c + k ≤ n → MC.SimpleBase A (summand 𝔶 c k)) (y' : MC.SimpleBase A 𝔶) {o : Bool}
    (ho : bif o then C.first = true else b + 2 * D.b ≤ C.k) : ∀ᶠ S in high A, ∀ (u : 𝔷.Units n S) d 𝔰 𝔵, ZetaOperatorFamily.IsUnits u C 𝔶 b → ZetaOperatorFamily.IsBd u C b d →
    Clear (C.c + b) 𝔶 S 𝔰 → Btw (sums (OO W) C (C.c + b) S) 𝔵 (sum C 𝔰) → Easy C S 𝔵 ∨ Simple C S 𝔵 → ∃ t, C.in₀ (OO W) D.K t ∈ ends₃ (OO W) C S ∧
      ∀ M, (𝔷.zetaAlphabet true S).Occurs o (C.c + b) M → M.ker ≤ (𝔷.zetaAlphabet true S).Q 𝔶 C d 𝔵 → Easy C S 𝔵 ∨ M.g t = 0 →
        ∃ (ν : NumberedSplittingAlgebra (𝔱.fr n S)) (s f : _), ν.OnFace (C.c + b) (𝔷.zetaAlphabet true S) C (.of o) s M f := by
  filter_upwards [KatzMeasure.ready 𝔱 y', KatzMeasure.exists_spot b 𝔷 e y y'.1, at_clear (𝔱 := 𝔱) (b := b) e y y'] with S r spot ac u d 𝔰 𝔵 hu bd cl w es
  have dp := TowerConstituents.deep r
  have := Fact.mk dp
  obtain ⟨ν⟩ : Nonempty (NumberedSplittingAlgebra (𝔱.fr n S)) := inferInstance
  obtain ⟨t, mt, ac⟩ := ac ν 𝔰 𝔵 cl.toBtw (.inr cl) w es
  refine ⟨_, mt, fun M oc le et => ⟨ν, by_contra fun no => ?_⟩⟩
  obtain ⟨B, K, _, _, _, _, _, _, g, f, ρ, χ, v, μ, inj, _, lf, kg, ef, eρ, eχ, eδ, ker, kz, as⟩ := spot u d 𝔰 𝔵 hu.katz bd cl w ν
  obtain ⟨disc, pr, a₁, a₂, pair, reg, si⟩ := ac B g f ρ (χ.comp S.toCl.toMonoidHom) kg ef eρ eχ fun a => (eδ a).trans (congrArg χ (S.toCl_out _).symm)
  obtain ⟨N, P, eP, st⟩ := 𝔷.exists_step ν dp r.large e ho
  obtain ⟨cl, st⟩ := st B f pair.char disc (fun a m => (eδ a).trans ((congrArg χ (show S.art a = 1 from m)).trans χ.map_one)) pr a₁ a₂
  obtain ⟨x, w, ex, un, k, miss⟩ := st M oc (fun s x h => no ⟨s, x, h⟩) K v (nonZeroDivisors K) (ker M le) zero_notMem_nonZeroDivisors
    fun c h => mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ inj).2 h)
  replace si := si M.k x un (et.imp_right (RingHom.congr_fun ex t).trans)
  rw [← KatzMeasure.last_one (y := P.y) (z := ν.y.st) (x.comp (Sh.lim _)) C.first eP] at si
  obtain ⟨ρ, pair, reg, si, as⟩ := KatzMeasure.cast_rank (n := n) (by have := C.sum; omega) pair reg si as
  have dr (𝔯 : BlockStep₂.Rings p 𝔷.W₀) (P : BlockStep₂.Step (𝔷.ctx dp r.large) 𝔯 n N) (f : 𝔯.Λ →+* B) (_ : IsLocalHom f) := P.drops (L := M.k) f
  obtain ⟨z, ne, dr⟩ := dr _ P f lf cl x un (KatzMeasure.lastChr_eq (z := ν.y.st) r.large (f.comp (Sh.lim _)) C.first eP eδ) pair reg si μ as
  refine miss _ (mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ inj).2 ne)) (Submodule.subset_span ⟨z, dr, ?_⟩)
  obtain rfl : w = _ := funext (kz w k)
  exact KatzMeasure.evp_algebraMap ..

end ArtinAllFields.EF.RankInduction₂.Purity₃
