import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RankOneLetters.PatchedEigenvector
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RankOneLetters.FlagComplex
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RankOneLetters.Rigidity
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
open CategoryTheory IsLocalRing Filter
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [IsScal p W] [CommRing A] {S T : F.Lev} {𝔣 : Frame W 0 S}
  [Algebra ℤ_[p] W] {𝔫 : Sh.Num F} {g : 𝕋 (OO W) F 0 →+* A} {val val' : 𝔣.Ops 𝔫 → A} {e Z Z' : 𝔣.Ops 𝔫} {u : 𝕋 (OO W) F 0}
open Sh (StageRingProduct TruncatedStageRing)
open Sh.OperatorProjectors (hAlg)

theorem hom_congr {𝓞 : Type*} [Ring 𝓞] {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} {c : Y ⟶ Y'} (h : Sh.IsHomotopyEquivalence c) (f : 𝓞 →+* End Y) {b} (k : Sh.Carries c f b) {j Z Z'}
    (z : HomologicalComplex.homologyMap (b (Z - Z')) j = 0) : hAlg j Y (f Z) = hAlg j Y (f Z') := by
  obtain ⟨e, k⟩ := Sh.OperatorProjectors.eqv_homologyMap_of_homotopyEquivalence j h k
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  exact LinearMap.ext fun y => e.map_eq_zero_iff.1 ((k _ y).trans congr($(z).hom (e y)))

theorem Rel.sub {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {y : Sh.Datum 1 (StageRingProduct R) S} {Z Z' : 𝔫.Ops 1 S R} (h : Rel 𝔫 y Z Z') :
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, MC.MainConjecturePropagation.KatzOperator.H₀ (((Z - Z') i).on (𝔫.X.principalSeriesAt (R i.1) (𝔫.lev S i.2) (𝔫.stageCharacter₂ y i)) ∅) = 0 :=
  Eventually.mono h fun i h => ((act 𝔫.X _ (𝔫.stageCharacter₂ y i)).toRingHom.map_sub (Z i) (Z' i)).trans (sub_eq_zero.2 h)

section
variable (𝔣 𝔫 g)
abbrev HeckeGraphSubsemiring : Subsemiring (𝔣.Ops 𝔫 × 𝕋 (OO W) F 0) := hk (sc 𝔫 S) 𝔣.x (fun v : Off S => 𝔫.hecke 1 S _ v.1.1 1) fun v => (uT (OO W) F 0).rev v.1 1

theorem exists_rep : ∃ f : 𝔣.Ops 𝔫 →+* End (𝔣.cx (𝔣.ord 𝔫) g), ⇑f = 𝔣.op (𝔣.ord 𝔫) g ∧ ∀ a, f (sc 𝔫 S a) = g (𝔣.x a) • 1 := ⟨MC.LValueAlgebra.ρ 𝔣 𝔫 g, rfl, fun a => by
  have : MC.LValueAlgebra.ρ 𝔣 𝔫 g (fun i => a i • 1) = g (𝔣.x a) • MC.LValueAlgebra.ρ 𝔣 𝔫 g 1 := NatTrans.congr_app (Sh.patchOp_smul (T := 1) (a := a) ..) _
  exact (congrArg _ (funext fun i => Algebra.algebraMap_eq_smul_one (a i))).trans (this.trans (congrArg _ (RingHom.map_one _)))⟩
end

seal Frame.cx Frame.op Sh.Num.patchedFlagComplex Sh.Num.patchedOperatorEnd act

namespace Root
variable (ρ : Root 𝔣) (dp : S.IsDeep) (full : S.Full)
include dp

theorem has_iff : 𝔣.Has (𝔣.ord 𝔫) g val ↔ 𝔣.Eigen g val ∧ ∃ c : Vec (𝔫.patchedFlagComplex (g.comp 𝔣.x) ⊥ ρ.y.st) 0, ∀ Z, c.val (𝔫.patchedOperatorEnd (g.comp 𝔣.x) ⊥ Z ρ.y.st) = val Z := by
  obtain ⟨f, h, k⟩ := ρ.he dp 𝔫 g
  rw [Frame.Has, show Sh.top (0 + 1) 𝔫.K = 0 by simp [Sh.top]]
  exact and_congr_right' (vec_iff h k val)

theorem val_eq (h : 𝔣.Has (𝔣.ord 𝔫) g val) (m : (e, u) ∈ HeckeGraphSubsemiring 𝔣 𝔫) (un : IsUnit u) {s} (r : Rel 𝔫 ρ.y.st (e * Z * e) (sc 𝔫 S s * e)) : g u * val Z = g (𝔣.x s) := by
  replace r := ((ρ.has_iff dp).1 h).2.elim fun c k => (k _).symm.trans ((r.val (MC.LValueAlgebra.ae' 𝔣 g) c).trans (k _))
  obtain ⟨eig, c, k⟩ := h
  obtain ⟨f, q, sc⟩ := exists_rep 𝔣 𝔫 g
  obtain rfl : (fun Z => lin c (f Z)) = val := funext fun Z => (congrArg c.val (congrFun q Z)).trans (k Z)
  exact val_cut m un f sc (lin c) c.one (fun v => eig v.1 v.2 1) r

include full

variable (𝔫) in
theorem cuts : ∃ ψ e u, (e, u) ∈ HeckeGraphSubsemiring 𝔣 𝔫 ∧ IsUnit u ∧ Cuts 𝔫 ρ.y.st ψ e := exists_cuts 𝔫 (ρ.ok dp) full (fun v => residue_rev v.1) (residue_x 𝔣)

include ρ in
theorem unique (h : 𝔣.Has (𝔣.ord 𝔫) g val) (h' : 𝔣.Has (𝔣.ord 𝔫) g val') : val = val' := funext fun Z => by
  obtain ⟨ψ, e, u, m, un, c⟩ := ρ.cuts 𝔫 dp full
  obtain ⟨s, r⟩ := c.cut Z
  exact (un.map g).mul_left_cancel ((ρ.val_eq dp h m un r).trans (ρ.val_eq dp h' m un r).symm)

theorem val_scal (h : 𝔣.Has (𝔣.ord 𝔫) g val) {c : StageRingProduct (TruncatedStageRing 𝔣.Λ)} (s : ∀ᶠ i in StageUltrafilter₃, Scal (𝔫.stageCharacter₂ ρ.y.st i) (Z i) (c i)) : val Z = g (𝔣.x c) := by
  obtain ⟨ψ, e, u, m, un, k⟩ := ρ.cuts 𝔫 dp full
  obtain ⟨a, r⟩ := k.cut Z
  refine ((un.map g).mul_left_cancel ((ρ.val_eq dp h m un r).trans (ρ.val_eq dp h m un (Z := sc 𝔫 S c) ((Eventually.and (k.scal s) r).mono fun _ h => h.1.trans h.2)).symm)).trans ?_
  obtain ⟨-, v, k⟩ := h
  obtain ⟨f, q, sc⟩ := exists_rep 𝔣 𝔫 g
  exact (k _).symm.trans ((congrArg v.val ((congrFun q _).symm.trans (sc c))).trans (((lin v).map_smul _ 1).trans ((congrArg (_ * ·) v.one).trans (mul_one _))))

theorem exists_has (κ : ∀ j, 𝔫.X.KroneckerData (TruncatedStageRing 𝔣.Λ j)) (h : ρ.IsGlob g) : ∃ val, 𝔣.Has (𝔣.ord 𝔫) g val := by
  obtain ⟨ψ, e, -, -, -, c⟩ := ρ.cuts 𝔫 dp full
  obtain ⟨val, c, eig⟩ := c.exists_vec (x := g.comp 𝔣.x) κ fun a m => by
    have ae := MC.LValueAlgebra.ae' 𝔣 g
    replace h (a) (m : a ∈ S.U) : g.comp 𝔣.x (algebraMap 𝔣.Λ _ (ρ.δ a).1) = 1 := (congrArg g (ρ.x_δ a)).trans (h.unit a m)
    generalize g.comp 𝔣.x = x at ae h
    have le := units_le 𝔫 (ρ.ok dp) (I := fun i => (RingHom.ker (x.comp (algebraMap 𝔣.Λ _))).map (algebraMap 𝔣.Λ (TruncatedStageRing 𝔣.Λ i.1))) fun a m i =>
      Ideal.mem_map_of_mem (algebraMap 𝔣.Λ (TruncatedStageRing 𝔣.Λ i.1)) (x := (ρ.δ a).1 - 1) (by rw [RingHom.mem_ker, RingHom.map_sub, RingHom.map_one, sub_eq_zero]; exact h a m)
    have ex {B C : Type} [CommRing B] [CommRing C] {f : B →+* C} {I : Ideal B} {c} (m : c ∈ I.map f) (s : Function.Surjective f) : ∃ b : I, f b = c :=
      let ⟨b, m, e⟩ := (Ideal.mem_map_iff_of_surjective f s).1 m; ⟨⟨b, m⟩, e⟩
    obtain ⟨b, k⟩ := Filter.skolem.1 ((m.and le).mono fun i h => ex (h.2 h.1) Ideal.Quotient.mk_surjective)
    have := ae (a - Sh.red 𝔣.Λ fun i => (b i).1) (k.mono fun _ h => sub_eq_zero.2 h.symm)
    rw [x.map_sub, sub_eq_zero] at this
    exact this.trans (kills_family (x.comp (Sh.red 𝔣.Λ)) fun i => (b i).2)
  refine ⟨val, (ρ.has_iff dp).2 ⟨fun v n k => ?_, c⟩⟩
  have : g ((uT (OO W) F 0).rev v k) = g.comp 𝔣.x (cf (ρ.y.st.δ 0 (frobeniusSection S v.1)).1 k) := by
    rw [map_coeff_one_sub_mul_X, RingHom.comp_apply, ρ.x_δ, h.frob v n, ← g.map_one, ← g.map_sub, ← map_coeff_one_sub_mul_X]
    obtain _ | _ | k := k
    exacts [congrArg g (rev_eq _ v).1, congrArg g (rev_eq _ v).2.1, congrArg g ((rev_eq _ v).2.2 k)]
  rw [this]; exact eig v.1 n k

variable [Algebra (ArtinSoluble.L.Op.Witt p) W] {k : Type} [Field k] [CharZero k] {γ : 𝕋 (OO W) F 0 →+* k} {j : ℤ}

variable (𝔫 γ j) in
theorem exists_hom : ∃ f : 𝔣.Ops 𝔫 →+* Module.End k ((𝔣.cx (𝔣.ord 𝔫) γ).homology j), (∀ Z, (HomologicalComplex.homologyMap (𝔣.op (𝔣.ord 𝔫) γ Z) j).hom = f Z) ∧
    (∀ a, f (sc 𝔫 S a) = γ (𝔣.x a) • 1) ∧ ∀ Z Z', Rel 𝔫 ρ.y.st Z Z' → f Z = f Z' := by
  obtain ⟨f, q, sc⟩ := exists_rep 𝔣 𝔫 γ
  obtain ⟨c, h, car⟩ := ρ.he dp 𝔫 γ
  have rig (Z Z' : 𝔣.Ops 𝔫) (r : Rel 𝔫 ρ.y.st Z Z') : ∀ x, x = (γ.comp 𝔣.ι).comp (Sh.lim _) → HomologicalComplex.homologyMap (𝔫.patchedOperatorEnd x ⊥ (Z - Z') ρ.y.st) j = 0 := by
    rintro _ rfl; exact ρ.rigid 𝔫 dp full r.sub _ j
  rw [← q] at car ⊢
  exact ⟨(hAlg j _).toRingHom.comp f, fun _ => rfl, fun a => (congrArg (hAlg j _) (sc a)).trans ((hAlg j _).commutes _), fun Z Z' r => hom_congr h f car (rig Z Z' r _ rfl)⟩

theorem isGlob (h : 𝔣.Occurs (𝔣.ord 𝔫) γ j) : ρ.IsGlob γ := by
  obtain ⟨f, q, sc, rel⟩ := ρ.exists_hom 𝔫 dp full γ j
  obtain ⟨z, ne, eig⟩ := h
  simp only [q] at eig
  have key {a b} (m : a ∈ HeckeGraphSubsemiring 𝔣 𝔫) (n : b ∈ HeckeGraphSubsemiring 𝔣 𝔫) (r : Rel 𝔫 ρ.y.st a.1 b.1) : γ a.2 = γ b.2 := smul_left_injective k ne <|
    (eigen_of_mem_hecke f sc m fun v => eig v.1 v.2 1).symm.trans ((LinearMap.congr_fun (rel _ _ r) z).trans (eigen_of_mem_hecke f sc n fun v => eig v.1 v.2 1))
  obtain ⟨ψ, e, u, m, un, c⟩ := ρ.cuts 𝔫 dp full
  refine ⟨fun a h => ?_, fun v n => ?_⟩
  · simpa only [ρ.x_δ, RingHom.map_one] using key (scalar_mem_hk (ρ.y.st.δ 0 a).1) (scalar_mem_hk 1) (rel_unit 𝔫 (ρ.ok dp) full h)
  · simpa only [Prod.snd_mul, γ.map_mul, (un.map γ).mul_left_inj, RingHom.map_neg, ρ.x_δ, rev_eq, neg_inj, γ.map_sub, γ.map_one] using
      (key (Subsemiring.mul_mem _ (hecke_mem_hk (⟨v, n⟩ : Off S)) m) (Subsemiring.mul_mem _ (scalar_mem_hk (-(ρ.y.st.δ 0 (frobeniusSection S v.1)).1)) m) (c.hecke n)).symm

include ρ in
theorem only (h : 𝔣.Has (𝔣.ord 𝔫) g val) (φ : A →+* k) (eq : γ = φ.comp g) {V : Type} [AddCommGroup V] [Module k V] {N : Submodule k ((𝔣.cx (𝔣.ord 𝔫) γ).homology j)}
    {π : _ →ₗ[k] V} (top : N.map π = ⊤) (r : Module.End k V) : letI H (Z) := (HomologicalComplex.homologyMap (𝔣.op (𝔣.ord 𝔫) γ Z) j).hom
    (∀ v : Off S, ∀ z ∈ N, H (𝔫.hecke _ S _ v.1.1 1) z ∈ N ∧ π (H (𝔫.hecke _ S _ v.1.1 1) z) = γ ((uT _ F 0).rev v.1 1) • π z) →
      (∀ z ∈ N, H Z z ∈ N ∧ π (H Z z) = r (π z)) → r = φ (val Z) • 1 := by
  obtain ⟨f, q, sc, rel⟩ := ρ.exists_hom 𝔫 dp full γ j
  obtain ⟨ψ, e, u, m, un, c⟩ := ρ.cuts 𝔫 dp full
  obtain ⟨s, c⟩ := c.cut Z
  simp only [q]
  exact fun a b => sub_cut f sc m un top a b (rel _ _ c) (by rw [eq]; exact (φ.map_mul _ _).symm.trans (congrArg φ (ρ.val_eq dp h m un c)))

end ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters.Root
