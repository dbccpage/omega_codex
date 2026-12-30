import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPointDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.MovedPoint
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Katz
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.S1
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O K : Type} [CommRing O] [IsCoef p O] [Field K] {Pa : Patched E O} {Th : Theory E O}
  {S : F.Lev} {n k N : ℕ} {j : Fin (n + 1)}

theorem exists_field {A : Type} [CommRing A] [IsNoetherianRing A] {𝔷} {y : (ℕ → A) →+* K} (ul : IsUltra 𝔷 y) (le : ∀ a ∈ 𝔷, y (fun _ => a) = 0) :
    ∃ (L : Type) (_ : Field L) (x : A →+* L) (G : UltraRing L →+* K), y = G.comp (OperatorCalculus.ultra x) := by
  obtain ⟨_, g, rfl⟩ := ul
  let r := UltraRing.map (residue (Localization.AtPrime 𝔷))
  have su : Function.Surjective r := (UltraRing.mk_surjective.comp residue_surjective.comp_left).forall.2 fun a => ⟨UltraRing.mk a, rfl⟩
  have k : RingHom.ker r ≤ RingHom.ker g := (le_maximalIdeal (RingHom.ker_ne_top r)).trans <| by
    rw [UltraRing.maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, Ideal.map_le_iff_le_comap]; exact le
  exact ⟨_, inferInstance, (residue (Localization.AtPrime 𝔷)).comp (algebraMap _ _), r.liftOfSurjective su ⟨g, k⟩,
    congrArg (·.comp (OperatorCalculus.ultra (algebraMap A _))) (r.liftOfSurjective_comp su ⟨g, k⟩).symm⟩

theorem par_head (le : k ≤ N) : IsPar (EisensteinContinuation₃.head S k N) :=
  ⟨⟨.mk' (fun t i => t (i.castLE le)) fun _ _ => rfl, continuous_pi fun _ => continuous_apply _⟩, fun _ => funext fun i => dif_pos i.2⟩

theorem low_eis (H : Pa.Imports) (hS : S.Large) (e) {δ : S.Tor (k + 1) →ₜ* S.Tor N} (par : IsPar δ) {y : (ℕ → S.𝔸 O N) →+* K} {𝔷 z} (ul : IsUltra 𝔷 y)
    (c : (base y).centre = 𝔷) (w : Pa.IsSeedWord (.id _) (𝔷.comap (push O δ)) z) {l} (hl : IsLetter l) :
    ∃ u : Oˣ, Pa.LowVal z e δ y l (base y ((u : O) • integ (Pa.tail δ le_rfl 0) l)) := by
  obtain ⟨L, _, x, G, rfl⟩ := exists_field ul fun a m => not_not.1 fun n => c.ge m (Ne.isUnit n)
  obtain rfl : Pt.centre x = 𝔷 := (Pt.centre_map x (G.comp (algebraMap L _))).symm.trans c
  have sd : S.IsSeedPt (Pt.pull x δ).centre := by have := w.seed; rwa [CyclicPatchedModules.Sd.comap_id] at this
  have ad := (CyclicPatchedModules.Sd.ad_of_word (CyclicPatchedModules.Sd.word_push (x := x) w par sd le_rfl)).ad
  have : IsCNL L := {}
  obtain ⟨u, hu⟩ := H.val_eis hS.polar e par le_rfl
  obtain ⟨v, d⟩ := H.defines hS.polar e (x := x) par sd ad
  replace hu := hu x _ sd ad (fun i a m => not_not.1 fun n => sd.eis_le (Ideal.mem_sup_right (Ideal.mem_iSup_of_mem i m)) (Ne.isUnit n)) [l] (by simpa)
  rw [MovedPoints.on_one, List.map_singleton, List.prod_singleton] at hu
  obtain ⟨-, a, b⟩ := d L (.id _) ⟨1, by simp [maximalIdeal_eq_bot]⟩
  have m := (b _).iff.1 hu
  rw [a, Ideal.map_id] at m
  obtain ⟨cut, a, b⟩ := d.move
  replace m := a.ge (Ideal.mem_map_of_mem _ m)
  rw [map_sub] at m
  exact ⟨u, cut.val_map G ((b fun _ => _).iff.2 m)⟩

theorem isUnit_factor_at_special_point (H : Pa.Imports) (σ : EisensteinContinuation₃.Spot Th S j) {e z} {y : (ℕ → S.𝔸 O (n + 2)) →+* σ.B} (hy : base y = σ.δ) (ul : IsUltra σ.δ.centre y)
    (w : Pa.IsSeedWord (.id _) (σ.δ.pull (EisensteinContinuation₃.head S (j + 1) _)).centre z) (u : MovedPoints.IsUltraMove Pa z (EisensteinContinuation₃.head S (j + 1) _) y)
    (ne : MovedPoints.lowestRankIdeal Pa z (EisensteinContinuation₃.head S (j + 1) _) e y ≠ ⊤) {i} (lt : j < i) {r}
    (v : Pa.LowVal z e (EisensteinContinuation₃.head S (j + 1) _) y (conv (Pa.tail (EisensteinContinuation₃.head S i.1 (n + 2)) le_rfl (j + 1)) (divBy O (S.glob i.succ) 1)) r) : IsUnit r := by
  have hl : IsLetter (divBy O (S.glob i.succ) 1) := isLetter_divBy _ isFn_one
  obtain ⟨c, h⟩ := low_eis H σ.large e (par_head (by omega)) (y := (residue _).comp y) (𝔷 := σ.δ.centre)
    (ul.imp fun _ ⟨g, h⟩ => ⟨(residue _).comp g, congrArg (residue _).comp h⟩) ((Pt.centre_map (base y) (residue _)).trans (by rw [hy])) w
    (hl.conv (Pa.tail (EisensteinContinuation₃.head S i.1 (n + 2)) le_rfl (j + 1)))
  replace h := (MovedPoints.low_sub (u.val_map (residue _) v)).1 h
  rw [u.lowestRankIdeal_comp_ringHom, (Ideal.map_eq_bot_iff_le_ker _).2 ((le_maximalIdeal ne).trans ker_residue.ge), Ideal.mem_bot, sub_eq_zero] at h
  refine .of_map (residue _) _ (h ▸ IsUnit.map (residue _) (x := base y _) ?_)
  obtain ⟨τ, a, b⟩ := PolarWords.exists_twist O (S.glob i.succ)
  rw [hy, Algebra.smul_def, RingHom.map_mul, hl.integ_conv, b _ _ isFn_one, int_one]
  let f := RingHom.comp σ.δ ((aug _ _).toRingHom.comp τ)
  have k {m} (le : m ≤ i.1) (t) : IsUnit (f (Pa.tail (EisensteinContinuation₃.head S m (n + 2)) le_rfl t)) := by
    rw [Patched.tail, map_prod]
    refine IsUnit.prod_iff.2 fun q _ => show IsUnit (σ.δ (aug _ _ (τ _))) from ?_
    have l : m ≤ n + 2 := by omega
    rw [a, PolarWords.aug_shift, PolarWords.comp_lower, show (EisensteinContinuation₃.head S m (n + 2)).comp (S.glob q) = S.glob (q.castLE l) from MovedPoints.head_glob (δ := .id _) l q]
    exact ((H.katz_zeta σ.large.1).map (σ.δ.pull _)).symm.isUnit (not_not.1 (σ.sp1.zeta (q.castLE l) i.succ
      (Nat.succ_lt_succ (q.2.trans_le le)) fun e => lt.ne' (Fin.succ_inj.1 e)))
  exact ((c.isUnit.map _).map σ.δ).mul (show IsUnit (f (_ * _)) by rw [f.map_mul]; exact (k le_rfl _).mul (k lt _))

end ArtinAllFields.CyclicPatchedModules.S1
