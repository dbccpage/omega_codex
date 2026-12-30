import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Theta.Stage
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Theta.Limit
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleDescent
open ArtinSoluble.L.Op (Witt)
open ArtinSoluble ArtinSoluble.CA
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {Q : F.Lev} {O : Type} [CommRing O] [ArtinSoluble.CA.IsCNL O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] {B : ArtinSoluble.L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫)
  {R : Type} [CommRing R] [ArtinSoluble.CA.IsCNL R] [ArtinSoluble.PComplete p R] [Algebra ℤ_[p] R] [Algebra (Witt p) R] [Ints p R] [Fits p R]

theorem DescentTheta.isChar [PComplete p O] (fx : ∀ w ∈ Q, w.IsFixed) {δ : Fin (n + 1) → Q.H →* Oˣ} (sm : ∀ i a, (δ i a).1 - 1 ∈ IsLocalRing.maximalIdeal O) (j : ℕ) :
    ArtinAllFields.Cx.IsChar p (𝔫.lev Q 0) fun i => (Units.map (algebraMap O (Sh.TruncatedStageRing O j)).toMonoidHom).comp ((δ i).comp ((𝔫.lim Q).comp (Pi.constMonoidHom ℕ _))) := by
  have m := PComplete.mem_maximalIdeal p O
  refine ⟨𝔫.isLev Q 0, Th.nil_st O m j, fun i => (Th.smooth_hom _ ((Th.pow_near 𝔫 fx (j + 1)).mono fun a ⟨y, e⟩ => ?_)).comp_continuous (ArtinAllFields.Cx.Lc.continuous_part _)⟩
  have := Iwasawa.pow_pow_sub_one_mem m (sm i y) (j + 1)
  rw [← Units.val_pow_eq_pow_val, ← map_pow, e] at this
  exact Units.ext (Ideal.Quotient.eq.2 this)

theorem exists_theta (fx : ∀ w ∈ Q, w.IsFixed) (g : O →+* R) [IsLocalHom g] (inj : Function.Injective g) {δ : Fin (n + 1) → Q.H →* Oˣ}
    (sm : ∀ i a, (δ i a).1 - 1 ∈ IsLocalRing.maximalIdeal O) {x : ArtinSoluble.MatRep F.G (Fin (n + 1)) O} {T} (hT : T = 𝔫.lev Q 0) {D : Op.EulerCycleRatio.HidaTheory.Dat p (n + 1) O ℂ T}
    (h : D.For 𝔫.X fun i => (δ i).comp ((𝔫.lim Q).comp (Pi.constMonoidHom ℕ _))) {H : Cx.Pl 𝔫.K → Polynomial O}
    (hH : ∀ v : F.Prime, v.place.IsFixed → H (𝔫.pl v 0) = (x (Gal.frob v)).charpolyRev) {k : ℕ} (le : k ≤ F.d * (n + 1) ^ 2) (occ : Sh.PatchedCuspForms.rank (𝔫.X.sys D.ps ∅) T H k ≠ 0) :
    ∃ θ, 𝔬.patchedTheta.IsEig (fun i => (Units.map g.toMonoidHom).comp (δ i)) (x.map g) θ := by
  subst hT
  have : PComplete p O := .of_mem (IsLocalRing.maximalIdeal O) fun u => PComplete.mem_maximalIdeal p R (map_natCast g p ▸ u.map g)
  have := DescentTheta.isScal p R
  obtain ⟨ϖ, φ, t⟩ := TupleFiniteness.FinitenessOnLine.exists_tow R
  have ch := Th.isChar 𝔫 (δ := fun i => (Units.map g.toMonoidHom).comp (δ i)) fx fun i a => by
    have := map_nonunit g _ (sm i a); rwa [map_sub, map_one] at this
  obtain ⟨l, one, vec, push, eig⟩ := DescentTheta.exists_vals h occ (fun j => (algebraMap R (Sh.TruncatedStageRing R j)).comp g) φ (fun j _ => t.comp j _) _ ch (fun _ _ _ => rfl) fun j =>
    DescentTheta.isBase_lat h (pow_ne_zero (j + 1) (IsDiscreteValuationRing.not_a_field O)) (DescentTheta.isChar fx sm j)
      (fun a m => Ideal.Quotient.eq_zero_iff_mem.2 (Iwasawa.pow_le_comap (IsLocalRing.map_maximalIdeal_le g) _ m)) fun _ _ => rfl
  refine DescentTheta.exists_isEig 𝔬 l t ch (by rw [abs_neg]; exact_mod_cast le) one vec push fun ⟨⟨v, f, nv⟩, i⟩ => ?_
  have hv := mt (Th.mem_fixed 𝔫 fx (Th.pl_eq_pl_zero_of_isFixed 𝔫 f)).1 nv
  have C (M : Matrix (Fin (n + 1)) (Fin (n + 1)) O) (i) : (M.map g).charpolyRev.coeff i = g (M.charpolyRev.coeff i) := by
    simp only [← Matrix.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim]; rw [Matrix.charpoly_map, Polynomial.coeff_map]
  refine DescentTheta.near_all l hv (fun i lt => (congrArg (DescentTheta.Near l _ _) (C (x (Gal.frob v)) _)).mpr ?_) i
  obtain ⟨m, ne, e⟩ := eig _ hv i lt
  rw [← hH v f]
  exact ⟨g m, (map_ne_zero_iff g inj).2 ne, e⟩

end ArtinAllFields.EF.MC.TupleDescent
