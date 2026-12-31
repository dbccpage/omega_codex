import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.CyclotomicTwistMeasure
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.VersalMatrices
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.VersalLevel.VersalPoints
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FormalDisc.DiscLetters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Versal
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.RigidFaces.RigidZetaProduct
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Gal RankInduction₂
open BlockStep₂ (ClassGroupModTorsion toG)
open scoped BlockStep₂.Dv
variable {p m : ℕ} [Fact p.Prime] {O O' K : Type} [CommRing O] [CommRing O'] [Field K] [CharP K p]

theorem coprime [IsRegularLocalRing O'] {U : Type} {z : O →+* K} (f : O →+* O') (le : ∀ x, z x ≠ 0 → IsUnit (f x)) {d : U → Purity₃.FaceLemmas.IntDerivation₂ O} (d' : U → Purity₃.FaceLemmas.IntDerivation₂ O')
    (e : ∀ a x, d' a (f x) = f (d a x)) {M : Matrix (Fin m) (Fin m) O} {c} (v : EisensteinContinuation₃.Versal z d M (M.map (d c))) {h} (a : h ∣ f M.det) (b : h ∣ f (d c M.det)) : IsUnit h := by
  by_contra u
  have V : EisensteinContinuation₃.Versal (residue O') d' (M.map f) ((M.map f).map (d' c)) := by
    simpa only [EisensteinContinuation₃.Versal, Matrix.map_map, RingHom.coe_comp, Function.comp_def, e] using
      v.of_ker_le ((residue O').comp f) fun x m => by_contra fun n => ((le x n).map (residue O')).ne_zero m
  rw [← e] at b
  rw [RingHom.map_det, RingHom.mapMatrix_apply] at a b
  rw [EisensteinContinuation₃.ConeAux.der_det] at b
  exact absurd ((Purity₃.versal_prime V (mt (isUnit_of_dvd_unit a) u) (mt (isUnit_of_dvd_unit b) u)).2.ge.trans
    ((Ideal.height_mono (Ideal.span_le.2 (Set.pair_subset (Ideal.mem_span_singleton.2 a) (Ideal.mem_span_singleton.2 b)))).trans (Ideal.height_span_singleton_le_one u))) (by decide)

theorem to_der {f : O → O} : (∃ d : O →+ O, (∀ μ, d μ = f μ) ∧ ∀ μ ν, d (μ * ν) = μ * d ν + ν * d μ) → ∃ d : Purity₃.FaceLemmas.IntDerivation₂ O, ∀ μ, d μ = f μ :=
  fun ⟨d, e, l⟩ => ⟨.mk' d.toIntLinearMap l, e⟩

variable [IsCNL O] [CharP O p] [IsCNL O'] [CharP O' p]
section
variable {E : ImagQuad p} {F : Fld E} {S : F.Lev} {ρ : MatRep F.G (Fin m) O} {G : Type} [CommGroup G] [TopologicalSpace G] [hG : IsFiniteZpModule p G]

variable (O G) in
include hG in
theorem perfect [PerfectField (ResidueField O)] : PerfectField (ResidueField (Iwasawa O G)) :=
  have : IsLocalHom (aug O G).toRingHom := ⟨fun a => (Iwasawa.isUnit_iff a).2⟩
  .of_ringEquiv (RingEquiv.ofBijective (ResidueField.map (aug O G).toRingHom) ⟨RingHom.injective _, residue_surjective.forall.2 fun r =>
    ⟨residue _ (algebraMap O _ r), congrArg (residue O) ((aug O G).commutes r)⟩⟩).symm

variable (rep : ρ.IsRep O S.set)
include rep
theorem twistBy_rep (γ : S.LevelClassGroup →ₜ* G) : (ρ.twistBy (γ.comp S.toCl)).IsRep (Iwasawa O G) S.set := by
  have : IsLocalHom (push O γ).toRingHom := ⟨fun a u => by rw [Iwasawa.isUnit_iff] at u ⊢; simpa using u⟩
  convert (Purity₃.FaceLemmas.univ_rep rep).localHom (push O γ).toRingHom
  refine MonoidHom.ext fun g => Matrix.ext fun i l => ?_
  change _ = push O γ (Purity₃.FaceLemmas.univ S ρ g i l)
  rw [Purity₃.FaceLemmas.univ_apply, map_mul, push_of, AlgHom.commutes]; rfl
theorem univ_rep : (ρ.twistBy (toG S)).IsRep (Iwasawa O (ClassGroupModTorsion S)) S.set := twistBy_rep rep (BlockStep₂.ClassGroupModTorsion.mk S)
theorem span_xi : Ideal.span {BlockStep₂.xi S ρ} = (ρ.twistBy (toG S)).selmerDetIdeal (Iwasawa O (ClassGroupModTorsion S)) S.set (S.set \ E.P) := (univ_rep rep).span_selDet (IsBalanced.xi F.le S.isLevel)

theorem xi_dvd (Φ : Iwasawa O (ClassGroupModTorsion S) →+* Iwasawa O' (ClassGroupModTorsion S)) [IsLocalHom Φ] {ρ' : MatRep F.G (Fin m) O'} (e : ∀ g i l, Φ (ρ g i l • of O (toG S g)) = ρ' g i l • of O' (toG S g)) :
    Φ (BlockStep₂.xi S ρ) ∣ BlockStep₂.xi S ρ' := by
  have : (ρ.twistBy (toG S)).map Φ = ρ'.twistBy (toG S) := MonoidHom.ext fun g => Matrix.ext fun i l => by
    change Φ (ρ.twistBy (toG S) g i l) = _
    simpa only [MatRep.twistBy_apply, Algebra.smul_def, Algebra.commutes] using e g i l
  rw [BlockStep₂.xi, BlockStep₂.xi, ← this]
  exact ((univ_rep rep).selmerDetGenerator_map (IsBalanced.xi F.le S.isLevel) Φ Φ fun _ => rfl).symm.dvd

theorem shift_dvd {χ L} (h : BlockStep₂.IsPair S ρ χ) (s : IsShift χ (BlockStep₂.xi S ρ) L) : (ρ.twist χ⁻¹).IsRep O S.set ∧ L ∣ BlockStep₂.xi S (ρ.twist χ⁻¹) := by
  obtain ⟨Φ, k, -⟩ := h.exists_shift le_rfl
  obtain rfl : L = Φ (BlockStep₂.xi S ρ) := BlockStep₂.Dv.ext_integ (p := p) fun l a => (s l a).trans (k _ l a).symm
  have : IsLocalHom Φ.toAlgHom.toRingHom := ⟨fun a u => by simpa using u.map Φ.symm⟩
  have lt := BlockStep₂.Dv.letter_chr (T := S) (χ := χ⁻¹) ⟨fun g => by simpa using h.small g⁻¹, fun g z => by simp [h.level g z]⟩
  have o (g) : χ (toG S g).out = χ g := χ.eq_iff.2 (h.level _ ((toG S).toMonoidHom.eq_iff.1 (Function.surjInv_eq (BlockStep₂.toG_surjective S) _)))
  have eo (g) : Φ (of O (toG S g)) = (χ⁻¹ g : O) • of O (toG S g) := BlockStep₂.Dv.ext_integ (p := p) fun l a => (k _ l a).trans (((a.mul lt).integ_of _).trans (by
    rw [a.integ_linear.map_smul, a.integ_of]; simp [o, mul_comm]))
  refine ⟨?_, xi_dvd rep Φ.toAlgHom.toRingHom fun g i l => ?_⟩
  · have : IsLocalHom (aug O (ClassGroupModTorsion S)).toRingHom := ⟨fun a => (Iwasawa.isUnit_iff a).2⟩
    convert (univ_rep rep).localHom ((aug O (ClassGroupModTorsion S)).toRingHom.comp Φ.toAlgHom.toRingHom)
    refine MonoidHom.ext fun g => Matrix.ext fun i l => ?_
    change _ = aug O _ (Φ (ρ.twistBy (toG S) g i l))
    simp [MatRep.twistBy_apply, eo]
  change Φ _ = _
  rw [map_smul, eo, smul_smul, mul_comm]; rfl

theorem xi_prod {r : Fin m → MatRep F.G (Fin 1) O} (hr : ∀ i, (r i).IsRep O S.set) (e : ∀ i g, r i g 0 0 = ρ g i i) (tri : ∀ g, (ρ g).BlockTriangular id ∨ (ρ g).transpose.BlockTriangular id) :
    BlockStep₂.xi S ρ ∣ ∏ i, BlockStep₂.xi S (r i) := by
  rw [← Ideal.span_singleton_le_span_singleton, ← Ideal.prod_span_singleton]
  simp only [span_xi rep, span_xi (hr _)]
  refine (ArtinSoluble.Selmer.selIdeal_prod F.odd (IsBalanced.xi F.le S.isLevel) (univ_rep rep) (fun i => univ_rep (hr i)) fun (g : F.G) => ?_).ge
  have k (i) : ((r i).twistBy (toG S) g).charpoly = .X - .C (ρ.twistBy (toG S) g i i) := by
    rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq, MatRep.twistBy_apply, e]; rfl
  have z {i l} (h : ρ g i l = 0) : ρ.twistBy (toG S) g i l = 0 := by rw [MatRep.twistBy_apply, h, map_zero, mul_zero]
  refine .trans ?_ (Finset.prod_congr rfl fun i _ => (k i).symm)
  obtain t | t := tri g
  · exact Matrix.charpoly_of_upperTriangular _ fun _ _ lt => z (t lt)
  · exact (Matrix.charpoly_transpose _).symm.trans (Matrix.charpoly_of_upperTriangular _ fun _ _ lt => z (t lt))

theorem of_versal [PerfectField (ResidueField O)] [Algebra O K] (hS : S.Full) (dp : S.IsDeep) (v : IsVersal O S (ρ.base K) {g | ∃ v, Wild v ∧ g ∈ Dec v})
    {κ : Type} [Field κ] [CharP κ p] (f : O →+* κ) (inj : Function.Injective f) : Moving (mapCoeff _ f (BlockStep₂.xi S ρ)) := by
  obtain ⟨r, M, u, -, P, -⟩ := (univ_rep rep).exists_square (IsBalanced.xi F.le S.isLevel)
  refine of_dvd (map_dvd _ (Ideal.span_singleton_le_span_singleton.1 ((span_xi rep).trans P.symbolIdeal_eq).ge)) fun h H => ?_
  obtain ⟨c, mc, -, red, z, -⟩ := F.exists_cyc
  choose φ hφ using exists_class (S := S)
  choose d hd using fun η => to_der (RigidZetaProduct.exists_der O (hφ η))
  choose d' hd' using fun η => to_der (RigidZetaProduct.exists_der κ (hφ η))
  have := FFinite.of_completeNoetherianLocal p O
  have : IsLocalHom (aug O (ClassGroupModTorsion S)).toRingHom := ⟨fun a => (Iwasawa.isUnit_iff a).2⟩
  have V := (Purity₃.FaceLemmas.versal_aux hS dp v rep (aug O (ClassGroupModTorsion S)).toRingHom (univ_rep rep) (by simp [MatRep.twistBy_apply]) (M' := M.map (d ⟨c, mc S⟩)) P d
    ((ZMod.castHom dvd_rfl _).comp PadicInt.toZMod) (fun η g i l => by
      rw [hd, RingHom.comp_apply, ZMod.castHom_apply, ← ZMod.natCast_val, ← Int.cast_natCast, ← hφ, ← zsmul_eq_mul, MatRep.twistBy_apply, ← Algebra.commutes, ← Algebra.smul_def]
      refine ext_integral.2 fun ψ => ?_
      rw [integral_wt, integral_single, ← Kernel.int_apply, map_zsmul, Kernel.int_apply, integral_single, smul_smul]; rfl) (c := ⟨c, mc S⟩) red (by simp)).1
  refine coprime (mapCoeff _ f) (fun x ne => ?_) d' (fun a x => by rw [hd, hd', wt_map]) V (by simpa only [RigidFaces.wt_one] using H 1 cyc_one) ?_
  · rw [Iwasawa.isUnit_iff, aug_mapCoeff]
    exact ((map_ne_zero_iff f inj).2 fun z => ne (by simp [z])).isUnit
  rw [hd, ← wt_map]
  refine H _ fun a b e => ?_
  have := (mc S).1 a (a⁻¹ * b)
  rw [mul_inv_cancel_left, (z (a⁻¹ * b)).2 (by rw [map_mul, map_inv, e, inv_mul_cancel]), add_zero] at this
  simp only [hφ, this]
end

variable {D : Setting p} {A : D.Cls} {S : D.K.Lev} [IsDomain O] [PerfectField (ResidueField O)] (lv : D.IsLevel A.set S) (l1 : S.L1)
variable (A) in
def Moves (ρ : MatRep D.K.G (Fin m) O) : Prop :=
  ∀ᶠ S in high A, ∀ (κ : Type) [Field κ] [CharP κ p] (f : O →+* κ), Function.Injective f → Moving (mapCoeff _ f (BlockStep₂.xi S ρ))
variable (A) in
def IsSep (l : D.K.G → O) : Prop := ∀ v : D.K.Prime, v.place ∈ A.set → ¬ IsOfFinOrder (l (frob v))
include lv l1

theorem moves_free {r : MatRep D.K.G (Fin 1) O} (rep : r.IsRep O S.set) (pro : ∀ g : D.K.G, ↑g ∈ EisensteinLadder.pKer S → r g = 1) (sep : IsSep A (r · 0 0))
    (wild : ∀ v, Wild v → ∃ g ∈ Dec v, r g 0 0 ≠ 1) : Moves A r := by
  have inj := IsFractionRing.injective O (FractionRing O)
  have ne {g} (h : r g 0 0 ≠ 1) : (r.base (FractionRing O) g - 1).det ≠ 0 := by simpa [sub_eq_zero]
  obtain ⟨v, a, -⟩ := StableLevel.exists_frob A S (map_one D.K.ε)
  have f : Purity₃.VersalLevel.Fit A (r.base (FractionRing O)) := by
    refine ⟨⟨top_unique fun x _ => ?_, frob v, fun _ => algebraMap O _ (r (frob v) 0 0), (deep_of_mem a).2 ⟨frob_mem v, (frob v).2⟩, by simp [Matrix.charpoly], fun s h o => ?_⟩,
      fun v w => (wild v w).imp fun _ => .imp_right ne, fun v a => ne fun z => sep v a (by simp only [z, IsOfFinOrder.one])⟩
    · rw [show x = x 0 0 • 1 from Matrix.ext (by simp [Fin.forall_fin_one])]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, map_one D.K.ε, map_one _⟩)
    · rw [Finset.prod_const] at o
      exact sep v a ((inj.isOfFinOrder_iff (f := (algebraMap O _).toMonoidHom)).1 (o.of_pow h.card_ne_zero))
  have le : high A ≤ far A := inf_le_left
  filter_upwards [le (Purity₃.far_versal (rep.base _) (fun g m => by simp [pro g m]) f.plain lv l1 (fun v w => ⟨f.inv w, f.dual.inv w⟩) f.reg), le (far_ge lv), le far_isLevel,
    Filter.mem_inf_of_right (Filter.mem_principal_self _)] with T ⟨a, b, V, h₁, h₂, h₃, h₄, h₅, h₆⟩ ge lv (lg : T.Large) κ _ _
  have full : T.Full := by first | exact lg.full | exact lg.toFull | exact lg.1 | exact lg.1.1
  have dp : T.IsDeep := by first | exact lv.2 | exact lv.2.1 | exact lv.1.deep | exact lv.1.isDeep
  exact of_versal (rep.mono ge) full dp ⟨a, b, V, h₁, h₂, h₃, h₄, fun ξ m g ⟨v, w, d⟩ => h₅ ξ m g ⟨v, w.mem S, d⟩, h₆⟩

theorem moves_one {r : MatRep D.K.G (Fin 1) O} (rep : r.IsRep O S.set) (pro : ∀ g : D.K.G, ↑g ∈ EisensteinLadder.pKer S → r g = 1) (sep : IsSep A (r · 0 0)) : Moves A r := by
  have := perfect O (Multiplicative ℤ_[p]) (p := p)
  let γ := ((lg S).comp (BlockStep₂.ClassGroupModTorsion.mk S)).comp S.toCl
  have au (g) : aug O _ (r.twistBy γ g 0 0) = r g 0 0 := by simp [MatRep.twistBy_apply]
  have M : Moves A (r.twistBy γ) := by
    refine moves_free lv l1 (twistBy_rep rep _) (fun g m => Matrix.ext (by simp [MatRep.twistBy_apply, γ, EisensteinLadder.toCl_pKer m, pro g m, Fin.forall_fin_one]))
      (fun v a o => sep v a (by simp only [← au]; exact (aug O _).toMonoidHom.isOfFinOrder o)) fun v w => (D.f1 _ w).imp fun g h => ⟨h.1, fun z => h.2 ?_⟩
    have := au g
    rw [z, map_one] at this
    rw [MatRep.twistBy_apply, ← this, map_one, mul_one, ← map_one (of O)] at z
    rw [← show PadicInt.toZMod (γ g).toAdd = D.K.σ g from (exists_log S).choose_spec.2.2 g, Iwasawa.of_injective z]; simp
  filter_upwards [M, (far_ge lv).filter_mono inf_le_left] with S' H le κ _ _ f inj
  have rep' : r.IsRep O S'.set := rep.mono le
  obtain ⟨π, hπ⟩ := BlockStep₂.exists_lower le
  refine untwist ((lg S).comp π) (fun ω a b e => ?_) (algebraMap _ (FractionRing (Iwasawa κ (Multiplicative ℤ_[p])))) ?_
  · change ω (lg S (π _)) = ω (lg S (π _))
    rw [hπ, hπ]; exact (forall_cyc (S := S) (Φ := Cyc)).1 (fun _ => id) ω a b e
  rw [T_map, mapCoeff_mapCoeff]
  refine of_dvd (map_dvd _ (xi_dvd rep' _ fun g i l => ?_)) (H _ _ ((IsFractionRing.injective _ _).comp (mapCoeff_injective inj)))
  rw [T_single, MatRep.twistBy_apply, ← Algebra.commutes, ← Algebra.smul_def, show (lg S).comp π (toG S' g) = γ g from congrArg (lg S) (hπ g)]

theorem moves {ρ : MatRep D.K.G (Fin m) O} (rep : ρ.IsRep O S.set) (pro : ∀ g : D.K.G, ↑g ∈ EisensteinLadder.pKer S → ρ g = 1) (tri : ∀ g, (ρ g).BlockTriangular id ∨ (ρ g).transpose.BlockTriangular id)
    (sep : ∀ i, ∃ l : D.K.G →* Oˣ, (∀ g, ρ g i i = l g) ∧ ∀ v : D.K.Prime, v.place ∈ A.set → ¬ IsOfFinOrder (l (frob v))) : Moves A ρ := by
  have ex (i) : ∃ r : MatRep D.K.G (Fin 1) O, r.IsRep O S.set ∧ (∀ g, r g 0 0 = ρ g i i) ∧ Moves A r := by
    obtain ⟨l, k, s⟩ := sep i
    obtain ⟨r, e⟩ : ∃ r : MatRep D.K.G (Fin 1) O, ∀ g a b, r g a b = ρ g i i := ⟨MatRep.twist 1 l, by simp [Fin.forall_fin_one, k]⟩
    have one {g} (h : ρ g = 1) : r g = 1 := Matrix.ext (by simp [e, h, Fin.forall_fin_one])
    have : r.IsRep O S.set := ⟨rep.p_mem, fun a b => by simpa only [e] using rep.cont i i, fun g m => one (rep.unr g m)⟩
    exact ⟨r, this, fun g => e g 0 0, moves_one lv l1 this (fun g m => one (pro g m)) fun v a => by simpa only [e, k, Units.isOfFinOrder_val] using s v a⟩
  choose r hr e M using ex
  filter_upwards [Filter.eventually_all.2 M, (far_ge lv).filter_mono inf_le_left] with T H le κ _ _ f inj
  refine of_dvd_prod ?_ fun i => H i κ f inj
  rw [← map_prod]
  exact map_dvd _ (xi_prod (rep.mono le) (fun i => (hr i).mono le) e tri)

end ArtinAllFields.EF.Rat.LinkedModules.RigidFaces.RigidZetaProduct
