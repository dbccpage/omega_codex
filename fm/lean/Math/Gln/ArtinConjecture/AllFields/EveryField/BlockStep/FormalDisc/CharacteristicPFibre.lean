import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FormalDisc.SimpleZeroStability
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FormalDisc.LetterPolynomials
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.NoPole
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.MatrixDefs
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace Dv
open ArtinSoluble Iwasawa IsLocalRing ArtinAllFields.CyclicPatchedModules
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O O' : Type} [CommRing O] [CA.IsCNL O] [PComplete p O] [CommRing O'] [CA.IsCNL O'] [PComplete p O']
  {ρ : MatRep F.G (Fin n) O} {χ : F.G →* Oˣ} {α β : F.G → ZMod p} {P : Prop}
  {ι k κ : Type} [Field k] [Field κ] [Algebra O k]

theorem exists_shift (pair : IsPair S ρ χ) : ∃ e : Iwasawa O (ClassGroupModTorsion S) ≃ₐ[O] Iwasawa O (ClassGroupModTorsion S), ∀ μ {α}, Lc S α →
    der χ μ α = integ (e μ) (cs S O α) ∧ wt (cs S O α * fun g : ClassGroupModTorsion S => (χ⁻¹ g.out : O)) μ = wt (cs S O α) (e μ) :=
  (pair.exists_shift le_rfl).imp fun e h μ α c => ⟨(h.1 μ _ c.letter).symm, ext_integ fun l k => by
    rw [integ_wt (p := p) _ (letter_der pair c) k, integ_wt (p := p) _ c.letter k, h.1 _ _ (c.letter.mul k), mul_right_comm]; rfl⟩

variable (S χ ι) in
structure Forms where
  (ap : ι → (∀ T : F.Lev, Iwasawa O (ClassGroupModTorsion T)) → Iwasawa O (ClassGroupModTorsion S)) (lift : Name S → ι) (own : Set ι) (D : ∀ α, Lc S α → own)
  ap_lift : ∀ ν m, ap (lift ν) m = algebraMap O _ (integral (m ν.T) ν.l)
  mem : ∀ ν : Name S, ν.T = S → lift ν ∈ own
  apply_eq_integral_letter : ∀ ν ∈ own, ∃ l, IsLetter l ∧ ∀ m, ap ν m = integ (mapCoeff _ (algebraMap O _) (m S)) l
  ap_D : ∀ α c m, ap (D α c) m = wt (cs S O α * fun g : ClassGroupModTorsion S => (χ⁻¹ g.out : O)) (m S)

variable (S ρ χ k) in
structure Fibre where
  (h : ℕ) (Z : ZetaOperators h F O) (c : k) (μ : ∀ T : F.Lev, Iwasawa O (ClassGroupModTorsion T)) (e : Set (Name S) → List (Name S) →₀ k)
  pair : IsPair S ρ χ
  reg : ∃ g, IsReg S ρ χ g ∧ (ρ g).charpoly.Splits
  ne : c ≠ 0
  fib : IsFibre S Z (algebraMap O k)
  hμ : ∀ T, IsDeepModulus S T → Associated (μ T) (xi T ρ)
  idem : ∀ 𝒯, IsIdem p (fun ν : Name S => c • Z.at_ (algebraMap O k) ν.l) (fun ν => algebraMap O k (integral (μ ν.T) ν.l)) 𝒯 (e 𝒯)

theorem isDeepModulus_self : IsDeepModulus S S := ⟨.refl _, fun _ a b => (b a).elim⟩

variable (V : Fibre S ρ χ k) (A : Forms S χ ι) (J : k →+* κ) (ℓ : ι →₀ κ) (own : ↑ℓ.support ⊆ A.own)
  (unit : evalLetters id (fun ν => J (algebraMap O k (aug O _ (A.ap ν V.μ)))) ℓ ≠ 0) (c : Cls S α)

def Fibre.table {X : Iwasawa O (ClassGroupModTorsion S) →+* DiscRing₂ κ} (d : IsDisc (J.comp (algebraMap O k)) X) : Table p (Name S) ι κ (DiscRing₂ κ) where
  h := V.h
  v₀ ν := (V.c • V.Z.at_ (algebraMap O k) ν.l).map J
  θ₀ ν := J (algebraMap O k (integral (V.μ ν.T) ν.l))
  v ν := .of fun i j => .C (J V.c) * X (A.ap ν (V.Z · i j))
  θ ν := X (A.ap ν V.μ)
  lift := A.lift
  const ν := by simp [← Matrix.ext_iff, A.ap_lift, d.const, ZetaOperators.at_, MvPowerSeries.algebraMap_apply]
  𝒯₀ := {ν | ν.T = S}
  𝒯 := {ν | IsGood S ν.T ρ χ}
  own := A.own
  e := _
  e₀ := _
  le ν (e : _ = _) := ⟨show IsGood S _ _ _ from e.symm ▸ ⟨isDeepModulus_self, fun _ a b => (b a).elim⟩, A.mem ν e⟩
  idem := idem_map (V.idem _) J (fun _ => rfl) fun _ => rfl
  idem₀ := idem_map (V.idem _) J (fun _ => rfl) fun _ => rfl
  span ν m := by
    obtain ⟨l, h, e⟩ := A.apply_eq_integral_letter ν m
    obtain ⟨s, c, q⟩ := exists_comb (fun i : Option (Fin V.h × Fin V.h) => mapCoeff _ (algebraMap O _) (i.elim (V.μ S) fun i => V.Z S i.1 i.2)) h
    simp only [Option.forall, Prod.forall, Option.elim, integral_coeff (p := p)] at q
    refine Set.mem_of_eq_of_mem ?_ (Submodule.sum_mem (t := s) _ fun φ _ => Submodule.smul_mem _ (X (c φ))
      (Submodule.subset_span (Set.mem_image_of_mem (x := (⟨S, isDeepModulus_self, φ⟩ : Name S)) _ rfl)))
    simp [Prod.ext_iff, ← Matrix.ext_iff, Prod.fst_sum, Prod.snd_sum, Matrix.sum_apply, e, q, A.ap_lift, Finset.mul_sum, mul_left_comm]
  ℓ := ℓ
  support_subset₂ := own
  unit := by rw [MvPowerSeries.isUnit_iff_constantCoeff, map_evalLetters _ _ _ id id (by simp [MvPowerSeries.algebraMap_apply])]; simpa [d.origin]
  Z := A.D 1 lc_one
  Za := A.D α c.lc
  Zσ := A.D _ cls_σ.lc

theorem Fibre.exists_disc [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O k] (f1 : F.F1) (large : S.Large) (deep : S.IsDeep) (h : Case χ α P (xi S ρ)) :
    ∃ (X : _) (d : IsDisc _ X), let t := V.table A J ℓ own unit c d; IsUnit (t.θ t.Z) ∨ t.Zero (DiscRing₂.s _) 1 ∨ t.Zero (DiscRing₂.s _) (DiscRing₂.γ _) ∧ P := by
  have := charP V.pair
  obtain ⟨cas, z₀⟩ := h.assoc V.pair c (V.hμ S isDeepModulus_self).symm
  obtain ⟨e, he⟩ := exists_shift V.pair
  have au (μ) : aug O _ (e μ) = der χ μ 1 := by rw [(he μ lc_one).1, cs_one, integ_one (p := p)]
  have one (m) : A.ap (A.D 1 lc_one) m = e (m S) := ext_integ fun l k => by rw [A.ap_D, (he _ lc_one).2, integ_wt (p := p) _ lc_one.letter k, cs_one, one_mul]
  have au' (α l) : aug O _ (A.ap (A.D α l) V.μ) = der χ (V.μ S) α := by rw [A.ap_D]; exact aug_wt (p := p) _ (letter_der V.pair l)
  have int (α l) {β} (b : Cls S β) : integ (A.ap (A.D α l) V.μ) (cs S O β) = der χ (V.μ S) (α * β) := by
    rw [A.ap_D, integ_wt (p := p) _ (letter_der V.pair l) b.lc.letter, mul_right_comm]; exact congrArg (integ _) (funext (by simp [cs]))
  have ad {β} (b : Cls S β) (g h) : cs S O β (g * h) = cs S O β g + cs S O β h := by simp [cs, b.out]
  have un {X : Iwasawa O (ClassGroupModTorsion S) →+* _} (d : IsDisc (J.comp (algebraMap O k)) X) {μ} (h : aug O _ μ ≠ 0) : IsUnit (X μ) := by simpa [MvPowerSeries.isUnit_iff_constantCoeff, d.origin]
  obtain z | z := ne_or_eq (der χ (V.μ S) 1) 0
  · obtain ⟨X, d, -⟩ := Dv.exists_disc (S := S) (J.comp (algebraMap O k)) ![] nofun ![] (by simp)
    exact ⟨X, d, .inl (un d ((au' _ _).trans_ne z))⟩
  have zero {X} (d : IsDisc _ X) (s : X (A.ap (A.D 1 lc_one) V.μ) = DiscRing₂.s κ) {γ} (g : Associated (X (A.ap (A.D _ cls_σ.lc) V.μ)) γ) : (V.table A J ℓ own unit c d).Zero (DiscRing₂.s κ) γ := by
    refine ⟨s, un d ((au' _ _).trans_ne (cas z).1), g, ?_⟩
    obtain ⟨g, reg, sp⟩ := V.reg
    obtain ⟨Q, q⟩ := no_pole (j := (algebraMap κ (DiscRing₂ κ)).comp J) (x := X.comp e.toRingHom) f1 large deep V.pair reg sp (z₀ z) (let ⟨φ, k⟩ := c.hom; ⟨φ, by rw [← k]; exact (h (z₀ z)).1⟩)
      V.fib V.ne V.hμ (V.idem _) (fun a => (congrArg X (e.commutes a)).trans (d.const a)) fun b ne => un d ((au b).trans_ne ne)
    have k (a a' b b' : Matrix (Fin V.h) (Fin V.h) (DiscRing₂ κ)) (q : a * b = a * b * a * Q) (ha : a' = a) (hb : b' = (.C (J V.c) : DiscRing₂ κ) • b) : a' * b' * a' ∣ a' * b' :=
      ⟨Q, by simp only [ha, hb, Matrix.mul_smul, Matrix.smul_mul, ← q]⟩
    exact k _ _ _ _ q (.trans (congrArg (evalWords id · _) (funext fun ν => ((V.table A J ℓ own unit c d).const ν).1)) (evp_matrix_map _ J _)) (Matrix.ext fun i j => congr(_ * X $(one (V.Z · i j))))
  obtain s | s := ne_or_eq (der χ (V.μ S) F.σ) 0
  · obtain ⟨X, d, q⟩ := Dv.exists_disc (J.comp (algebraMap O k)) ![A.ap (A.D 1 lc_one) V.μ] (by simp [au', z]) ![0] fun x k => by
      simpa [int _ _ c, (cas z).1] using k _ c.lc.letter (ad c)
    exact ⟨X, d, .inr (.inl (zero d (q 0) (associated_one_iff_isUnit.2 (un d ((au' _ _).trans_ne s)))))⟩
  obtain ⟨m, β, b, det⟩ := (cas z).2 s
  obtain ⟨X, d, q⟩ := Dv.exists_disc (J.comp (algebraMap O k)) ![A.ap (A.D 1 lc_one) V.μ, A.ap (A.D _ cls_σ.lc) V.μ] (by simp [au', z, s]) id fun x q => by
    have q₁ := q _ c.lc.letter (ad c)
    have q₂ := q _ b.lc.letter (ad b)
    have det := J.injective.ne ((IsFractionRing.injective O k).ne det)
    simp [int _ _ c, int _ _ b] at q₁ q₂ det
    have two {x y a b c d : κ} (_ : x * a + y * b = 0) (_ : x * c + y * d = 0) (_ : ¬ a * d = c * b) : x = 0 ∧ y = 0 := by
      rename_i u v w
      constructor <;> refine mul_right_cancel₀ (sub_ne_zero.2 w) ?_
      exacts [by linear_combination d * u - b * v, by linear_combination a * v - c * u]
    exact Fin.forall_fin_two.2 (two q₁ q₂ det)
  exact ⟨X, d, .inr (.inr ⟨zero d (q 0) (.of_eq (q 1)), m⟩)⟩

end Dv

end ArtinAllFields.EF.BlockStep₂
