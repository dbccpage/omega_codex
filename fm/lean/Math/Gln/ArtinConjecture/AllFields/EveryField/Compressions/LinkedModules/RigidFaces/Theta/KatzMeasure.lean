import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.Theta.MeasureConvolution
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.KatzRankOne
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CancellationLemmas.ProductRules
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.DirectSums.Quotient
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.DirectSums.Points
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Rat.LinkedModules.RigidFaces.RigidFaceTheta
open Gal RankInduction₂ RankInduction₂.Purity₃ IsLocalRing ArtinSoluble.Iwasawa Function
open ArtinSoluble (Iwasawa PComplete)
open ArtinSoluble.CA (IsCNL)
open Pat (OO ultraLimitHom)
open MC (𝕆 𝔸 co)
open BlockStep₂ (ClassGroupModTorsion)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] {D : Setting p} {n b : ℕ} {S T : D.K.Lev} {C : Cut n} {B k : Type} [CommRing B] [IsCNL B] [CommRing k]

open ArtinSoluble in
theorem exists_chr [PComplete p B] (l : S ≤ T) (g : 𝒰 W D.K 0 →+* B) [IsLocalHom g] (ker : sols W 0 S ≤ RingHom.ker g) (s : Bool) :
    ∃ χ : T.LevelClassGroup →* Bˣ, (∀ a, (χ a).1 - 1 ∈ maximalIdeal B) ∧ ∀ a, (χ (T.toCl a)).1 = g ((uS W D.K 0).mat (bif s then a⁻¹ else a) 0 0) := by
  obtain ⟨ρ, e, un, c⟩ := DirectSums.exists_mat g ker
  obtain ⟨χ, h⟩ : ∃ χ : D.K.G →* Bˣ, ∀ a, (χ a).1 = ρ a 0 0 := ⟨MonoidHom.toHomUnits ⟨⟨(ρ · 0 0), by simp⟩, fun _ _ => by simp [Matrix.mul_apply]⟩, fun _ => rfl⟩
  have sm (a) : g ((uS W D.K 0).mat a 0 0) - 1 ∈ maximalIdeal B := by
    rw [← g.map_one, ← g.map_sub, show (uS W D.K 0).mat a 0 0 = ((uS W D.K 0).x a).y 0 0 by simp [Sol.mat, toMat_apply]]
    have k {R : Type} [CommRing R] (P : Sol D.K 0 R) : (P.x a).y 0 0 - 1 = P.co (.x a (.y 0 0)) := by simp [Sol.co, ElementCoordinate.val]
    rw [k]; exact map_nonunit g _ (Summands₂.universalSolution_coord_mem (O := W) (D := D) _)
  have has := (S.has_of_adic _ (PComplete.mem_maximalIdeal p B) (χ := χ) (fun a => by rw [h, e]; exact sm a) ((isCont_char_iff (χ := χ)).1 (by simpa only [h] using c inferInstance ‹_› 0 0))
    fun w o a i => Units.ext (by rw [h, un a ⟨w, o, i⟩]; rfl)).mono l
  suffices ∃ χ : T.LevelClassGroup →* Bˣ, ∀ a, (χ (T.toCl a)).1 = g ((uS W D.K 0).mat (bif s then a⁻¹ else a) 0 0) from
    this.imp fun χ h => ⟨fun a => by rw [← T.toCl_out a, h]; exact sm _, h⟩
  cases s
  exacts [⟨T.desc χ, fun a => by rw [T.desc_toCl has, h, e, cond_false]⟩, ⟨(T.desc χ)⁻¹, fun a => by rw [MonoidHom.inv_apply, ← map_inv, ← map_inv, T.desc_toCl has, h, e, cond_true]⟩]

theorem other_eq {g : 𝒰 W D.K n →+* k} {𝔠 : Cond D.K} (le : 𝔠.all W n S ≤ RingHom.ker g) : g.comp (C.other W D.K).toRingHom = g.comp (subMap W D.K n C.c' C.k').toRingHom :=
  RingHom.ext fun r => (RingHom.sub_mem_ker_iff g).1 (le (Ideal.mem_of_dvd _ (C.other_sub r) (Ideal.mem_sup_right Cond.Eqn.w.mem)))

theorem glob_const {Λ : Type} [CommRing Λ] [IsCNL Λ] (f : Λ →+* B) [IsLocalHom f] {u : (𝔸 Λ S.H)ˣ} {c} (e : u.1 = algebraMap Λ _ c) :
    IsUnit (f c) ∧ MC.glob S T (MC.measureRingMap f u.1) = mapCoeff _ (algebraMap B (𝕆 B)) (algebraMap B _ (f c)) := by
  rw [IsScalarTower.algebraMap_apply Λ (𝕆 Λ)] at e
  refine ⟨.map f (by_contra fun n => MC.𝕆.maximalIdeal_eq.ge (Ideal.mem_map_of_mem (algebraMap Λ (𝕆 Λ)) (I := maximalIdeal Λ) n) ?_), ?_⟩
  · simpa only [e, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using (u.isUnit.map (proj ⊤)).map (MonoidAlgebra.lift (𝕆 Λ) (𝕆 Λ) _ 1)
  · rw [e, MC.measureRingMap, mapCoeff_algebraMap, mapCoeff_algebraMap, ← MC.𝕆.of_C, MC.𝕆.map_of, PowerSeries.map_C, MC.𝕆.of_C]
    exact AlgHom.commutes _ _

variable [Algebra ℤ_[p] W] {𝔱 : ComplexChoices W D} [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} {u : 𝔷.Units n S} {r : Bool}

theorem exists_const (h : ZetaOperatorFamily.KatzConst u) (T s) (g : C.𝕋₃ (OO W) D.K →+* B) [IsLocalHom g] :
    ∃ w : OO W, IsUnit (g (algebraMap _ _ w)) ∧ CancellationLemmas₂.unit T u (none, s) g = mapCoeff _ (algebraMap B (𝕆 B)) (algebraMap B _ (g (algebraMap _ _ w))) := by
  obtain ⟨c, e⟩ := h s
  have := glob_const (T := T) (g.comp ((C.in₀ (OO W) D.K).toRingHom.comp (𝔱.fr n S).ι)) e
  rw [RingHom.comp_apply, RingHom.comp_apply, (𝔱.fr n S).scalar, show (C.in₀ (OO W) D.K).toRingHom _ = _ from (C.in₀ (OO W) D.K).commutes (ultraLimitHom W c)] at this
  exact ⟨_, this⟩

theorem conv_of (dp : S.IsDeep) {κ} {φ : B →+* k} {a a' c : (𝔷.zetaAlphabet r S).L → k} {w ζ : Iwasawa B T.LevelClassGroup} (t : CancellationLemmas₂.TimesAt κ φ a a' c (mapCoeff _ (algebraMap B (𝕆 B)) w))
    (h : ∀ U (g : T.LevelClassGroup) j ok, a' ⟨(κ, ⟨T, U, g, j⟩), ok⟩ = φ (if j = 0 then (proj U ζ).coeff g else 0)) {ℓ : OpenSubgroup T.LevelClassGroup × T.LevelClassGroup → (𝔷.zetaAlphabet r S).L}
    (hℓ : ∀ c, (ℓ c).1 = (κ, ⟨T, c.1, c.2, 0⟩)) : Conv φ (push _ (BlockStep₂.ClassGroupModTorsion.mk T) (w * ζ)) (a ∘ ℓ) (c ∘ ℓ) := by
  obtain ⟨m, x, -, μ, -, s, -⟩ := id t
  have cf (r : B) (k) : MC.𝕆.coeff k (algebraMap B _ r) = if k = 0 then r else 0 := by
    rw [← MC.𝕆.of_C, MC.𝕆.coeff_of, PowerSeries.coeff_C]; split_ifs <;> first | rfl | omega
  replace t := t.isMeas (x' := fun _ : Unit => 1) (μ' := fun _ => mapCoeff _ (algebraMap B (𝕆 B)) ζ) dp s fun U g j ok => by
    rw [h, Fintype.sum_unique, one_mul, MC.co, coeff_proj_mapCoeff, cf]
  choose ν e using fun i => exists_part (MC.𝕆.isLinear_coeff 0).mk' (μ i)
  have key {a : (𝔷.zetaAlphabet r S).L → k} (ζ) (h : ZetaOperatorFamily.IsMeas φ κ T a x fun i => mapCoeff _ (algebraMap B (𝕆 B)) ζ * μ i) :
      HasMass (∑ i, x i • mapCoeff _ φ (push _ (BlockStep₂.ClassGroupModTorsion.mk T) (ν i) * push _ (BlockStep₂.ClassGroupModTorsion.mk T) ζ)) (a ∘ ℓ) := fun U g l k => by
    rw [int_sum, comp_apply, show ℓ (U, g) = ⟨(κ, ⟨T, U, g, 0⟩), hℓ (U, g) ▸ (ℓ _).2⟩ from Subtype.ext (hℓ _), h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_mul (push B (BlockStep₂.ClassGroupModTorsion.mk T)), ← mass_push _ U g l k, mul_comm (ν i)]
    exact congrArg (x i * φ ·) (e i ζ U g)
  refine ⟨m, x, fun i => push _ (BlockStep₂.ClassGroupModTorsion.mk T) (ν i), by simpa only [map_one, mul_one] using key (a := a) 1 (by simpa only [map_one, one_mul] using s), key _ fun U g j ok => ?_⟩
  simp only [t U g j ok, Fintype.sum_prod_type, Fintype.sum_unique, mul_one, RingHom.map_mul, mul_right_comm _ (μ _)]

variable [PComplete p B] (dp : S.IsDeep) (hS : S.Large) (l : S.DeepLE T) (g : 𝒰 (OO W) D.K n →+* B) [IsLocalHom g] {o : OO 𝔷.W₀ →+* B}
  (ho : ∀ w, o (ultraLimitHom _ w) = g (algebraMap (OO W) _ (ultraLimitHom W fun i => algebraMap _ W (w i))))
include dp hS l ho

theorem exists_scalar (e : n = 0) (ker : Cond.all (OO W) n {} S ≤ RingHom.ker g) (s : Bool) : ∃ χ : T.LevelClassGroup →* Bˣ, (∀ a, (χ a).1 - 1 ∈ maximalIdeal B) ∧
    (∀ a, (χ (T.toCl a)).1 = g ((uS (OO W) D.K n).mat (bif s then a⁻¹ else a) 0 0)) ∧ ∀ {k : Type} [CommRing k] (φ : B →+* k) {val},
      (𝔱.fr n S).Has ((𝔱.fr n S).ord 𝔱.𝔫) (φ.comp (g.comp (data (OO W) D.K n).toRingHom)) val → ∀ U (a : T.LevelClassGroup) j, val (𝔷.op n S ((none, s), ⟨T, U, a, j⟩)) =
        φ (if j = 0 then (proj U (BlockStep₂.Dv.wt (fun a => (χ a).1) (mapCoeff _ o ((Pat.real 𝔷.𝒪.κ).katz T)))).coeff a else 0) := by
  subst e
  obtain ⟨χ, sm, h⟩ := exists_chr l.1 g (le_sup_left.trans ker) s
  obtain ⟨v, has, -⟩ := has_one 𝔱 dp hS (g := g.comp (data (OO W) D.K 0).toRingHom) fun _ m => ker m
  refine ⟨χ, sm, h, fun φ val has' U a j => ?_⟩
  rw [(has_one 𝔱 dp hS (g := φ.comp (g.comp (data (OO W) D.K 0).toRingHom)) fun _ m => (congrArg φ (ker m)).trans φ.map_zero).unique has' (has.map φ), comp_apply,
    𝔷.katz_one dp hS l ker ho has (χ := fun a => (χ a).1) h (letter_chr sm), ← (coeff_eq _ U a).2, BlockStep₂.Dv.integ_wt (p := p) _ (letter_chr sm) (coeff_eq 0 U a).1, mul_comm, Pi.mul_def]

theorem exists_zeta (e : C.k' = 0) (ku : ZetaOperatorFamily.KatzConst u) (le : (zer D b {C.edge}).all (OO W) n S ≤ RingHom.ker g) (s : Bool) : ∃ (w : OO W) (χ : T.LevelClassGroup →* Bˣ),
    IsUnit (g (algebraMap _ _ w)) ∧ (∀ a, (χ a).1 - 1 ∈ maximalIdeal B) ∧ (∀ a, (χ (T.toCl a)).1 = g (((uS (OO W) D.K n).sub C.c' 0).mat (bif s then a⁻¹ else a) 0 0)) ∧
    ∀ {k : Type} [CommRing k] {φ : B →+* k}, Injective φ → ∀ {x}, φ.comp g = x → ∀ {val} {a c : (𝔷.zetaAlphabet true S).L → k},
      (𝔱.fr C.k' S).Has ((𝔱.fr _ S).ord 𝔱.𝔫) ((x.comp (C.other (OO W) D.K).toRingHom).comp (data (OO W) D.K _).toRingHom) val →
      ZetaOperatorFamily.Times u (x.comp (C.data₃ (OO W) D.K).toRingHom) a (val ∘ (𝔷.zetaAlphabet true S).op C.k') c → ∀ {ℓ : OpenSubgroup T.LevelClassGroup × T.LevelClassGroup → (𝔷.zetaAlphabet true S).L}, (∀ c, (ℓ c).1 = ((none, s), ⟨T, c.1, c.2, 0⟩)) →
        Conv φ (algebraMap B _ (g (algebraMap _ _ w)) * push _ (BlockStep₂.ClassGroupModTorsion.mk T) (BlockStep₂.Dv.wt (fun a => (χ a).1) (mapCoeff _ o ((Pat.real 𝔷.𝒪.κ).katz T)))) (a ∘ ℓ) (c ∘ ℓ) := by
  obtain ⟨w, hw⟩ := exists_const ku T s (g.comp (C.data₃ (OO W) D.K).toRingHom)
  rw [RingHom.comp_apply, show (C.data₃ (OO W) D.K).toRingHom _ = _ from (C.data₃ (OO W) D.K).commutes w] at hw
  obtain ⟨χ, sm, h, v⟩ := exists_scalar dp hS l (g.comp (C.other (OO W) D.K).toRingHom) (o := o) (fun w => (ho w).trans (congrArg g ((C.other (OO W) D.K).commutes _).symm)) e
    (fun _ m => le (DirectSums.other_le m)) s
  refine ⟨w, χ, hw.1, sm, fun a => ?_, ?_⟩
  · have z {m} (e : m = 0) (a) : ((uS (OO W) D.K n).sub C.c' 0).mat a 0 0 = ((uS (OO W) D.K n).sub C.c' m).mat a 0 0 := by subst e; rfl
    rw [h, other_eq le, z e, DirectSums.sub_mat (DirectSums.Half.le (C := C) (.inr ⟨rfl, rfl⟩))]; rfl
  · rintro k _ φ inj _ rfl val a c has t ℓ hℓ
    rw [RingHom.comp_assoc] at t
    rw [RingHom.comp_assoc _ g, RingHom.comp_assoc] at has
    have := conv_of dp (hw.2 ▸ CancellationLemmas₂.timesAt inj t (none, s) T) (fun U a j _ => v φ has U a j) hℓ
    rwa [map_mul, AlgHom.commutes] at this

end ArtinAllFields.EF.Rat.LinkedModules.RigidFaces.RigidFaceTheta
