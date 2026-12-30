import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.ConjugacyClass
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerStabilizers.Transfer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralLayerStatement
import Gln.AnabelianGeometry.Foundations.Assembly.Ultraproduct.LimitFunctionField
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.Closed
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.FunctionField

noncomputable section

namespace PadicSections
namespace G
namespace CanonicalGeneratorTransfer

open B LabelledGroupData UltralimitFunctionField CanonicalInertiaGenerator LimitLayerStabilizers

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

def CanTr : Prop :=
  ForallLayerHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As fun J nuL _ P j =>
    ∀ e, IsInducedLayerMap (m := m) (b := b) S nu ze Sf pl As J nuL P j e →
      ∀ z : ∀ i, ℕ → k i, (∀ i, twRoots (k i) l (z i)) →
      ∀ Vf : ∀ i, HPlace (k i) (L i), ((∃ c, Vf = S c) ∨ (∃ a, Vf = P a)) →
      ∀ᶠ i in (U : Filter ℕ),
        ∃ (Wi : towerPlace (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)))
          (Ws : towerPlace (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))),
          Wi.1.comap (algebraMap (L i) _) = (Vf i).1 ∧ Ws.1.comap (algebraMap Sf _) = (pl Vf).1 ∧
          e i (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ _ l (max j m)) (cw (z i) Wi)) =
            QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ _ l (max j m)) (cw (fun a => mk U (fun i => z i a)) Ws)

omit [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)] in
theorem rootsL (z : ∀ i, ℕ → k i) (hz : ∀ i, twRoots (k i) l (z i)) :
    twRoots (UP U k) l (fun a => mk U (fun i => z i a)) := by
  intro a
  refine ⟨⟨?_, fun d hd => ?_⟩, ?_⟩
  · rw [← map_pow, ← map_one (Ideal.Quotient.mk (eventuallyZeroIdeal U k))]
    congr 1; funext i; exact (hz i a).1.pow_eq_one
  · rw [← map_pow, ← map_one (Ideal.Quotient.mk (eventuallyZeroIdeal U k))] at hd
    obtain ⟨i, hi⟩ := (mk_eq_ae _ _ hd).exists
    exact (hz i a).1.dvd_of_pow_eq_one d hi
  · rw [← map_pow]; congr 1; funext i; exact (hz i a).2

omit [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)] in
theorem natCast_ne (hl0 : ∀ i, (l : k i) ≠ 0) : (l : UP U k) ≠ 0 := by
  intro h
  have h1 : (l : UP U k) = mk U (fun _ => (l : k _)) := by
    rw [← map_natCast (Ideal.Quotient.mk (eventuallyZeroIdeal U k)) l]; rfl
  rw [h1, ← map_zero (Ideal.Quotient.mk (eventuallyZeroIdeal U k))] at h
  obtain ⟨i, hi⟩ := (mk_eq_ae _ _ h).exists
  exact hl0 i hi

theorem limBase (hyp : FramedCurveLimitHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    twBase (UP U k) Sf As l := by
  obtain ⟨hstd, -, -, -, hl, hl0, -, -, hiota, -, -, -, hAs, hAsal⟩ := hyp
  have hK : IsAlgClosed (UP U k) := ultraproductAlgClosed_U1 U k (fun i => (hstd i).1)
  obtain ⟨S', pl', hS', ⟨hFF, -⟩, -, -⟩ := ultralimit_function_field U g hstd
  have hrange : ∀ x : Sf, iota x ∈ S' := fun x => by
    have : iota x ∈ (S' : Set (UP U L)) := by rw [hS', ← hiota]; exact ⟨x, rfl⟩
    exact this
  let f : Sf →+* S' :=
    { toFun := fun x => ⟨iota x, hrange x⟩
      map_one' := Subtype.ext (map_one iota)
      map_mul' := fun x y => Subtype.ext (map_mul iota x y)
      map_zero' := Subtype.ext (map_zero iota)
      map_add' := fun x y => Subtype.ext (map_add iota x y) }
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy => iota.toRingHom.injective (congrArg Subtype.val hxy), fun z => ?_⟩
    have : (z : UP U L) ∈ Set.range iota := by rw [hiota, ← hS']; exact z.2
    obtain ⟨x, hx⟩ := this
    exact ⟨x, Subtype.ext hx⟩
  have hSf : IsFunField (UP U k) Sf :=
    UnivA.isFunField_transfer (RingEquiv.refl _) (RingEquiv.ofBijective f hbij).symm
      (fun c => by
        apply (RingEquiv.ofBijective f hbij).injective
        rw [RingEquiv.apply_symm_apply]
        exact Subtype.ext (iota.commutes c).symm) hFF
  exact ⟨hK, hSf, hAs, hAsal, hl, natCast_ne hl0⟩

theorem dat_can' {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] {l' : ℕ}
    (hb : twBase K F E l') (m' b' j' : ℕ) {n' s' : ℕ} {Q' : Type} [Group Q']
    (S' : Fin n' → HPlace K F) (nuS : towerGaloisGroup₂ K F E l' (Set.range S') →* Q') {z : ℕ → K}
    (hz : twRoots K l' z) {ze' : K} (hzb : z b' = ze') (P' : Fin s' → HPlace K F) (t : ℕ)
    (x : (FrattiniFrame.dat K F E l' m' b' j' S' nuS ze' P').Gp) :
    x ∈ (FrattiniFrame.dat K F E l' m' b' j' S' nuS ze' P').can t ↔
      ∃ V, FrattiniFrame.labAt S' P' t = some V ∧ ∃ W : towerPlace K F E l' (FrattiniFrame.labelledPlaces S' P'),
        W.1.comap (algebraMap F _) = V.1 ∧ ∃ β : ℕ,
          x = QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l' (FrattiniFrame.labelledPlaces S' P')) l' (max j' m')) (cw z W) ^
            (1 + l' ^ b' * β) := by
  subst hzb
  exact dat_can K F E hb m' b' j' S' nuS hz P' t x

theorem conj_map {G H : Type} [Group G] [Group H] (f : G →* H) (a c : G) (r : ℕ) :
    f (a * c ^ r * a⁻¹) = f a * f c ^ r * (f a)⁻¹ := by
  rw [map_mul, map_mul, map_inv, map_pow]

theorem inducedPreservesCanonicalGensGeneral_of_tr (hT : CanTr (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    InducedPreservesCanonicalGensGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro hyp J nuL hnu s P hP j e he
  obtain ⟨hstd, -, -, -, hl, hl0, hA, hSi, -⟩ := id hyp
  have hbi : ∀ i, twBase (k i) (L i) (A i) l := fun i =>
    ⟨(hstd i).1, (hstd i).2.1, (hA i).1, (hA i).2, hl, hl0 i⟩
  have hroots : ∀ i, ∃ z : ℕ → k i, twRoots (k i) l z ∧ z b = ze i := fun i => by
    have := (hstd i).1
    exact UniformizerRootLayer.roots hl (hl0 i) (hSi i).2.2.2.2
  choose z hz hzb using hroots
  have hzs := rootsL (U := U) z hz
  have hzsb : (fun a => mk U (fun i => z i a)) b = mk U ze := by
    show mk U (fun i => z i b) = mk U ze
    congr 1; funext i; exact hzb i
  have hbL := limBase S nu ze Sf iota pl As hyp
  have hTr := hT hyp J nuL hnu s P hP j e he z hz
  have hall := Filter.eventually_all.2 fun t : Fin (n + s) => hTr (vf S P t) (vf_eq_or_eq S P t)
  filter_upwards [he.1, hall] with i hb hi
  intro t x
  rw [dat_can' (hbi i) m b j _ _ (hz i) (hzb i), dat_can' hbL m b j _ _ hzs hzsb]
  by_cases ht : t < n + s
  · obtain ⟨Wi, Ws, h1, h2, h3⟩ := hi ⟨t, ht⟩
    rw [labAt_i S P ⟨t, ht⟩ i, labAt_s S Sf pl P ⟨t, ht⟩]
    simp only [Option.some.injEq, exists_eq_left']
    refine (CanonicalGeneratorConjugacy.can_cls (hbi i) (hz i) _ Wi h1 b (max j m) x).trans
      (Iff.trans ?_ (CanonicalGeneratorConjugacy.can_cls hbL hzs _ Ws h2 b (max j m) (e i x)).symm)
    constructor
    · rintro ⟨y, β, rfl⟩
      exact ⟨e i y, β, (conj_map (e i) y _ _).trans (by rw [h3]; rfl)⟩
    · rintro ⟨y, β, hy⟩
      obtain ⟨y', rfl⟩ := hb.2 y
      refine ⟨y', β, hb.1 ?_⟩
      exact hy.trans ((conj_map (e i) y' _ _).trans (by rw [h3]; rfl)).symm
  · rw [labAt_none _ _ t ht, labAt_none _ _ t ht]
    simp

end CanonicalGeneratorTransfer
end G
end PadicSections
