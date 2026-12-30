import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.TwoFlagLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.HeckeFraction
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Branches.Loci
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {X : Ctx W A} {n b m : ℕ} {S : D.K.Lev}

theorem forms_eq (L₁ : IsHighLevel X (n + n + 1) b S) (L₂ : IsHighLevel X (n + n + 1) (n + 1 + b) S) (pos : 0 < m) (ex : X.𝔱.Exchange (X.Z _ S) (X.𝔜.pt 0 (n + n + 1)) b)
    (rb : RibbonAt (uT (OO W) D.K (n + n + 1)).w (fun m => fam X _ b m S ⊔ (fam X _ (n + 1 + b) m S).map (swapParameters _ D _)) (RankInduction₂.hecke ((RankInduction₂.split D b n).locus (X.𝔜.pt 0 _) S)))
    {U : Type} [CommRing U] {x₁ x₂ : _ →+* U} {G J 𝔷} (h : Flags X n b S x₁ x₂ G J 𝔷) {f} (hf : f ∈ words X (n + n + 1) S)
    (s₁ : Simple X b m (X.B.Z 0 n b S) f) (s₂ : Simple X (n + 1 + b) m (X.B.Z 0 n b S) f) {Q₁ Q₂ : Polynomial (PlainUniversalRingEmpty (OO W) D (n + n + 1))} {c₁ c₂}
    (k₁ : X.IsForm b m (X.B.Z 0 n b S) (Polynomial.aeval (MonoidAlgebra.single f 1 : X.Poly _ S) Q₁) c₁)
    (k₂ : X.IsForm (n + 1 + b) m (X.B.Z 0 n b S) (Polynomial.aeval (MonoidAlgebra.single f 1 : X.Poly _ S) Q₂) c₂) :
    ∀ T ∈ words X (n + n + 1) S, x₁ (c₁ T.1) * x₂ (c₂ 1) - x₂ (c₂ T.1) * x₁ (c₁ 1) ∈ G m := by
  intro T hT
  have hs := L₁.unob.hecke_split (b := b) (by have := L₂.fits; omega)
  obtain ⟨⟨ra₁, reg₁⟩, ra₂, reg₂⟩ := And.intro (regAt_split L₁ n) (regAt_split L₂ n)
  have e₁ := h.hecke
  rw [← hs] at ra₂ reg₂
  have sw : swapParameters (OO W) D (n + n + 1) (uT _ _ _).w = (uT _ _ _).w := congrArg (·.w) (universalHeckeData_map_swap (O := OO W) (D := D) (n := n + n + 1))
  obtain ⟨R, _, _, _, g, e, val, val', cen, ir, r, r', ag⟩ := ex
  generalize RankInduction₂.hecke ((RankInduction₂.split D b n).locus (X.𝔜.pt 0 (n + n + 1)) S) = 𝔥 at *
  have e₂ : (J.comap x₂).comap (plainDataHom _ D _) = 𝔥.comap (swapParameters _ D _) := Ideal.ext fun _ => by simp only [← e₁, Ideal.mem_comap, h.swap]
  obtain ⟨R', _, _, φ, _, z⟩ := HeckeFractionArc.exists_quot (Ideal.pow_mem_of_mem (maximalIdeal R) ir.not_isUnit m pos)
  have t₁ := HeckeFractionArc.reads (m := m) r cen reg₁ φ ((z _).2 dvd_rfl)
  have t₂ := HeckeFractionArc.reads (m := m) r' (by rw [← cen]; rfl) reg₂ φ ((z _).2 (dvd_of_eq (congrArg (g · ^ m) sw.symm)))
  have q := h.ribbonData.prime
  obtain ⟨E₁, sl₁, H₁⟩ := HeckeFractionArc.frac L₁ pos (q.comap x₁) (L₁.ribbonData.1.one.ge.trans (h.ribbonData.one ▸ h.c₁ 1)) ((Ideal.comap_mono h.le).trans h.z₁.le) e₁ ra₁ s₁ k₁ t₁
  obtain ⟨E₂, sl₂, H₂⟩ := HeckeFractionArc.frac L₂ pos (q.comap x₂) (L₂.ribbonData.1.one.ge.trans (h.ribbonData.one ▸ h.c₂ 1)) ((Ideal.comap_mono h.le).trans h.z₂.le) e₂ ra₂ s₂ k₂ t₂
  obtain ⟨⟨α₁, β₁, n₁, m₁, a₁⟩, α₂, β₂, n₂, m₂, a₂⟩ := And.intro (H₁ T) (H₂ T)
  have eq : form (lin X (φ ∘ val)) _ _ = form (lin X (φ ∘ val')) _ _ :=
    HeckeFractionArc.form_agree (t₁.1.isCoef L₁) (t₂.1.isCoef L₂) (words X _ S).toSubmonoid (fun T m => congrArg φ (ag _ (HeckeFractionArc.const L₁ m))) hf hT sl₁ sl₂
  have arc : α₁ * swapParameters _ D _ β₂ - swapParameters _ D _ α₂ * β₁ ∈ (Ideal.span {g (uT _ _ _).w ^ m}).comap g := by
    refine Ideal.mem_span_singleton.2 ((z _).1 ?_)
    replace a₂ : φ (g (swapParameters _ D _ β₂)) * _ = φ (g (swapParameters _ D _ α₂)) := a₂
    replace a₁ : φ (g β₁) * _ = φ (g α₁) := a₁
    simp only [RingHom.map_sub, RingHom.map_mul, ← a₁, ← a₂, eq]; ring
  rw [IsRibbon.comap_eq (m := m) rb (HeckeFractionArc.arc_ribbon ir) cen (Branches₂.sat_le_comap (HeckeFractionArc.arc_ribbon ir) g (sup_le (fun x h => Ideal.mem_span_singleton.2 (r.mem m x h))
    (Ideal.map_le_iff_le_comap.2 fun x h => Ideal.mem_span_singleton.2 (by rw [← sw]; exact r'.mem m x h))) cen.le) le_rfl] at arc
  have key : x₁ (plainDataHom _ D _ _) ∈ G m := Branches₂.sat_le_comap h.ribbonData (x₁.comp (plainDataHom _ D _).toRingHom) (sup_le (fun x k => h.c₁ m ((L₁.ribbonData.2 m).2.2.ge k))
    (Ideal.map_le_iff_le_comap.2 fun x k => show x₁ (plainDataHom _ D _ (swapParameters _ D _ x)) ∈ G m from h.swap x ▸ h.c₂ m ((L₂.ribbonData.2 m).2.2.ge k))) e₁.le arc
  replace m₁ := Ideal.mem_comap.1 (h.c₁ m m₁)
  replace m₂ := Ideal.mem_comap.1 (h.c₂ m m₂)
  simp only [map_sub, map_mul, ← h.swap] at key m₁ m₂
  refine h.ribbonData.cancel m _ (x₁ (plainDataHom _ D _ β₁) * x₂ (plainDataHom _ D _ β₂)) (q.mul_notMem (fun k => n₁ (e₁.le k)) fun k => n₂ (e₂.le k)) ?_
  convert add_mem (sub_mem ((G m).mul_mem_left (x₂ (plainDataHom _ D _ β₂) * x₂ (c₂ 1)) m₁) ((G m).mul_mem_left (x₁ (plainDataHom _ D _ β₁) * x₁ (c₁ 1)) m₂))
    ((G m).mul_mem_left (x₁ (c₁ 1) * x₂ (c₂ 1)) key) using 1
  ring

end ArtinAllFields.EF.Rat.ThinPolynomials
