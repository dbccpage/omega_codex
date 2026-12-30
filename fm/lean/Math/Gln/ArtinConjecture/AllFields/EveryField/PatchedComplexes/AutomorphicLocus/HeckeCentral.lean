import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.IntegralFunctions
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaRules
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaCoefficients.FiniteSubalgebra
noncomputable section
namespace ArtinAllFields.EF.Sh.AutomorphicLocus
open CategoryTheory RankInduction₂ IsLocalRing
variable {p : ℕ} [Fact p.Prime] {W R L : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] {D : Setting p} {n : ℕ} {S : D.K.Lev} {𝔣 : RankInduction₂.Frame W n S} {𝔫 : Num D.K}
  {Z : Set (𝔣.Ops 𝔫)} {τ : 𝔣.Tower 𝔫} {g : 𝕋 (OO W) D.K n →+* R} {J 𝔮 : Ideal (𝕋 (OO W) D.K n)} {T U : 𝔣.Ops 𝔫}

theorem ae_frame (φ : OO 𝔣.Λ →+* R) : FactorsThroughGerm (φ.comp (Sh.lim 𝔣.Λ)) := FactorsThroughGerm.comp (by exact factorsThroughGerm_of_isLim (A := ArtinSoluble.UltraRing (ArtinSoluble.UltraRing 𝔣.Λ)) (isLim_lim 𝔣.Λ)) φ

theorem op_scalar {A : ℕ → Type} [∀ j, CommRing (A j)] (x : StageRingProduct A →+* R) (V : Tower n 𝔫.K A) (a : StageRingProduct A) :
    (𝔫.op (S := S) x ⊥ fun i => a i • 1).app V = x a • 𝟙 _ := by
  have o : 𝔫.op x ⊥ (1 : 𝔫.Ops n S A) = 1 := patchOp_one _ _ _ _ _ fun _ _ h => h.elim
  have s : (𝔫.op (S := S) x ⊥ fun i => a i • 1) = x a • 𝔫.op x ⊥ (1 : 𝔫.Ops n S A) := patchOp_smul ..
  exact NatTrans.congr_app (s.trans (congrArg _ o)) V

variable (Z) in
def scalar (a : StageRingProduct (TruncatedStageRing 𝔣.Λ)) : 𝔣.polys Z := ⟨fun i => a i • 1, Subring.subset_closure (.inr (.inr ⟨a, rfl⟩))⟩

theorem frame_scalar (a : StageRingProduct (TruncatedStageRing 𝔣.Λ)) : 𝔣.op τ g (fun i => a i • 1) = g (𝔣.x a) • 𝟙 _ := op_scalar ..

theorem central (hZ : ∀ T ∈ Z, 𝔣.IsLetter T) (t : T ∈ 𝔣.polys Z) (u : U ∈ 𝔣.polys ∅) : End.of (𝔣.op τ g T) ∈ homotopyCentralizer (𝔣.op τ g U) := by
  refine mem_cent_of_mem_subring_closure (𝔣.exists_opHom τ g) t fun T t => mem_cent_symm (mem_cent_of_mem_subring_closure (𝔣.exists_opHom τ g) u ?_)
  rintro _ (⟨⟨⟩⟩ | ⟨v, k, rfl⟩ | ⟨a, rfl⟩)
  · apply mem_cent_symm
    have mul (T U : 𝔣.Ops 𝔫) (h : ArtinAllFields.OperatorCalculus.Htpy (𝔣.op τ g (T * U)) (𝔣.op τ g (U * T))) : End.of (𝔣.op τ g T) ∈ homotopyCentralizer (𝔣.op τ g U) := by
      obtain ⟨f, e⟩ := 𝔣.exists_opHom τ g
      rw [← e] at h ⊢; rw [f.map_mul, f.map_mul] at h; exact ⟨h.some.symm⟩
    obtain t | ⟨v', k', rfl⟩ | ⟨a, rfl⟩ := t
    · apply mul; apply patchOp_htpy; exacts [ae_frame (g.comp 𝔣.ι), (hZ T t).comm v k]
    · exact mul _ _ (𝔣.hecke_comm ..)
    · exact mem_cent_of_eq_smul_id (frame_scalar a)
  · exact mem_cent_of_eq_smul_id (frame_scalar a)

theorem val_scalar {val} (h : 𝔣.Has τ g val) (a) : val (scalar Z a).1 = g (𝔣.x a) := by
  obtain ⟨c, k⟩ := h.2
  rw [← k, scalar, frame_scalar]
  exact (c.ℓ.map_smul _ c.v).trans (by rw [c.one]; exact mul_one _)

variable (𝔣) in
theorem exists_rw (g : 𝕋 (OO W) D.K n →+* R) (w : g (uT _ _ n).w = 0) : ∃ g' : FrameRingQuotient 𝔣 →+* R, ∀ a, g' (toRw 𝔣 a) = g (𝔣.ι a) :=
  ⟨Ideal.Quotient.lift _ (g.comp 𝔣.ι) ((Ideal.span_singleton_le_iff_mem (RingHom.ker _)).2 ((congrArg g ((𝔣.ι_X _).trans (congrArg _ 𝔣.var_w))).trans w)), fun _ => rfl⟩

instance : IsNoetherianRing (FrameRingQuotient 𝔣) :=
  have : IsNoetherianRing (OO 𝔣.Λ) := inferInstanceAs (IsNoetherianRing (ArtinSoluble.UltraRing (ArtinSoluble.UltraRing 𝔣.Λ)))
  inferInstanceAs (IsNoetherianRing (_ ⧸ _))

theorem toRw_surj : Function.Surjective (toRw 𝔣) := Quot.mk_surjective
theorem rw_surj (a : FrameRingQuotient 𝔣) : ∃ s, toRw 𝔣 (Sh.lim 𝔣.Λ s) = a := (toRw_surj.comp (isLim_lim 𝔣.Λ).1) a

variable (Z J) in
structure HeckeValueRing where
  H : Type
  [ring : CommRing H] [dom : IsDomain H]
  h : 𝕋 (OO W) D.K n →+* H
  θ : 𝔣.polys Z →+* H
  ω : H →+* FractionRing (𝕋 (OO W) D.K n ⧸ J)
  int : h.IsIntegral
  inj : Function.Injective ω
  ω_h : ∀ a, ω (h a) = RankInduction₂.gen J a
  ω_θ : ∀ T, ω (θ T) = 𝔣.theta J T.1
  line : 𝔣.IsLine 𝔫 J
  letter : ∀ T ∈ Z, 𝔣.IsLetter T
attribute [instance] HeckeValueRing.ring HeckeValueRing.dom

theorem gen_zero {J : Ideal R} {a} : RankInduction₂.gen J a = 0 ↔ a ∈ J := (IsFractionRing.to_map_eq_zero_iff (x := Ideal.Quotient.mk J a)).trans Ideal.Quotient.eq_zero_iff_mem

theorem den_gen (J : Ideal R) [J.IsPrime] : Den (RankInduction₂.gen J) J := fun x => by
  obtain ⟨⟨⟨a⟩, ⟨b⟩, m⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (R ⧸ J)) x
  exact ⟨a, b, mt Ideal.Quotient.eq_zero_iff_mem.2 (nonZeroDivisors.ne_zero m), (mul_comm ..).trans e⟩

theorem integral_gen {E : Type*} [Ring E] {J : Ideal R} [J.IsPrime] (θ : E →+* FractionRing (R ⧸ J)) {s} (fg : (Submodule.span R s).FG) (e : s = Set.range θ) :
    ∃ (H : Type) (_ : CommRing H) (_ : IsDomain H) (h : R →+* H) (t : E →+* H) (ω : H →+* FractionRing (R ⧸ J)),
      h.IsIntegral ∧ Function.Injective ω ∧ (∀ a, ω (h a) = RankInduction₂.gen J a) ∧ ∀ T, ω (t T) = θ T := by
  subst e; exact exists_integral (RankInduction₂.gen J) θ fun T => ThetaCoefficients.integral_of_fg θ.range.toSubmonoid fg ⟨T, rfl⟩

theorem nonempty_heckeValueRing {Y} (dp : S.IsDeep) (le : Cond.all (OO W) n {} S ≤ Y) (q : Y.IsPrime) (line : 𝔣.IsLine 𝔫 (RankInduction₂.hecke Y)) (hZ : ∀ T ∈ Z, 𝔣.IsLetter T) :
    Nonempty (HeckeValueRing Z (RankInduction₂.hecke Y)) := by
  have := line.prime
  obtain ⟨θ, e⟩ := line.exists_hom hZ
  obtain ⟨H, _, _, h, t, ω, a, b, c, d⟩ := integral_gen θ (line.fg dp q le hZ) ((Set.image_eq_range _ _).trans (congrArg Set.range (funext e).symm))
  exact ⟨H, h, t, ω, a, b, c, fun T => (d T).trans (e T), line, hZ⟩

namespace HeckeValueRing
variable (K : HeckeValueRing Z J)

theorem ker {a} : K.h a = 0 ↔ a ∈ J := by rw [← K.inj.eq_iff, K.ω_h, K.ω.map_zero, gen_zero]
theorem th {T : 𝔣.polys Z} {a b} : 𝔣.Th J T.1 a b ↔ K.h b * K.θ T = K.h a := by rw [← K.inj.eq_iff, K.ω.map_mul, K.ω_h, K.ω_h, K.ω_θ, RankInduction₂.Frame.Th]

theorem frac : Den K.h J := fun x => by
  have := K.line.prime
  simpa only [← K.inj.eq_iff, K.ω.map_mul, K.ω_h] using den_gen J (K.ω x)

theorem den (r : RegAt J 𝔮) : Den K.h 𝔮 := fun x => by
  obtain ⟨a, b, nb, e⟩ := K.frac x
  obtain ⟨a', b', n, k⟩ := ThetaCoefficients.exists_denom K.line.prime r (.id _) K.h (fun _ => K.ker.1) (K.int x) e nb
  simp only [← K.ker, map_sub, map_mul, RingHom.id_apply] at k nb
  exact ⟨a', b', n, mul_left_cancel₀ nb (by linear_combination K.h b' * e - k)⟩

theorem θ_scalar (a) : K.θ (scalar Z a) = K.h (𝔣.ι (Sh.lim _ a)) := K.inj <| by
  obtain ⟨_, -, on⟩ := K.line.line
  rw [K.ω_θ, K.ω_h]; exact val_scalar on.has a

theorem eig {Ω : Type} [Field Ω] (η : K.H →+* Ω) (inj : Function.Injective η) : ∃ g : 𝕋 (OO W) D.K n →+* Ω, (∀ a, g a = η (K.h a)) ∧
    ∃ v : Vec (𝔣.cx (𝔣.ord 𝔫) g) (top (n + 1) 𝔫.K), ∀ (T : 𝔣.polys Z) y, ((𝔣.cx (𝔣.ord 𝔫) g).d _ (top (n + 1) 𝔫.K + 1)).hom y = 0 →
      v.ℓ (((𝔣.op _ g T.1).f _).hom y) = η (K.θ T) * v.ℓ y := by
  have := K.line.prime
  have ker (a) : η (K.h a) = 0 ↔ a ∈ J := (map_eq_zero_iff η inj).trans K.ker
  obtain ⟨φ, hφ⟩ : ∃ φ : _ →+* Ω, ∀ a, φ (RankInduction₂.gen J a) = η (K.h a) := exists_frac (η.comp K.h) ker
  obtain ⟨e, su, on⟩ := K.line.line
  obtain ⟨-, v, pr, val⟩ := on.map φ
  refine ⟨φ.comp (RankInduction₂.gen J), hφ, v, fun T y z => ?_⟩
  rw [(eig_of_comm pr (linearCombination_mem_cent fun U m => mem_cent_symm (central K.letter T.2 (su U (Finsupp.support_mapRange m))))).1 y z, val]
  obtain ⟨a, b, nb, e⟩ := K.frac (K.θ T)
  refine congrArg (· * _) (mul_left_cancel₀ (mt (ker b).1 nb) ?_)
  rw [← map_mul, e, ← hφ, ← hφ]
  exact (φ.map_mul ..).symm.trans (congrArg φ (K.th.2 e))

theorem on (ξ : K.H →+* R) (hξ : ∀ a, ξ (K.h a) = g a) {e} (m : e ∈ Submodule.span R (Set.range fun T : 𝔣.polys Z => 𝔣.op τ g T.1)) {v : Vec _ (top (n + 1) 𝔫.K)}
    (pr : v.IsProj e) (val : ∀ T : 𝔣.polys Z, v.val (𝔣.op τ g T.1) = ξ (K.θ T)) : ∃ (e : 𝔣.Ops 𝔫 →₀ R) (val : _), (∀ T ∈ e.support, T ∈ 𝔣.polys Z) ∧ 𝔣.CutsOutRankOneEigenmodule τ g e val ∧
      ∀ T ∈ 𝔣.polys Z, ∀ a b, 𝔣.Th J T a b → g b * val T = g a := by
  obtain ⟨e, su, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination R (v := 𝔣.op τ g) (s := 𝔣.polys Z) (x := e)).1 (by rw [Set.image_eq_range]; exact m)
  replace su : ∀ T ∈ e.support, T ∈ 𝔣.polys Z := su
  refine ⟨e, fun T => v.val (𝔣.op τ g T), su, ⟨fun w hw i T => ?_, v, pr, fun _ => rfl⟩, fun T m a b k => ?_⟩
  · have m (Z) : 𝔫.hecke _ S _ w.1 i ∈ 𝔣.polys Z := Subring.subset_closure (.inr (.inl ⟨_, _, rfl⟩))
    have mul (T U : 𝔣.Ops 𝔫) : 𝔣.op τ g (T * U) = 𝔣.op τ g U ≫ 𝔣.op τ g T := by
      obtain ⟨f, h⟩ := 𝔣.exists_opHom τ g; rw [← h]; exact f.map_mul T U
    have : K.θ ⟨_, m Z⟩ = K.h ((uT _ _ n).rev w i) := K.inj <| by
      obtain ⟨_, -, on⟩ := K.line.line
      have one : 𝔣.theta J (1 : 𝔣.Ops 𝔫) = 1 := (K.ω_θ 1).symm.trans (K.ω.comp K.θ).map_one
      simpa only [K.ω_θ, K.ω_h, one, one_mul, mul_one] using (on.1 w hw i 1).1
    simp only [mul]
    rw [← hξ, ← this, ← val]
    exact (eig_of_comm pr (linearCombination_mem_cent fun U u => central K.letter (su U u) (m ∅))).2 _
  · simpa only [map_mul, hξ, ← val] using congrArg ξ ((K.th (T := ⟨T, m⟩)).1 k)

end ArtinAllFields.EF.Sh.AutomorphicLocus.HeckeValueRing
