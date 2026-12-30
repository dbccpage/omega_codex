import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.ApproximateExactness
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LimitModels.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Finset GenericFibreTheory.Rational Robustness.Ranks Lift.Worlds
open Language.Thick (coh)
open Transport.Frame (irreg)
open Lift (Support numbers)
open FormsAsCovers.Bound.Flat (Values)

section
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r K : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring R] [BigLength R] {A : Rich 𝔸} {h : G} {𝒰 : Set (Lift.Chart A)} {M M' M'' : GrMod 𝒜 (Spaces R)} {e η : ℝ} {V U : Values}

namespace Partial

def mono (p : Partial h 𝒰 K e M M') (l : e ≤ η) : Partial h 𝒰 K η M M' := { p with near n m := (p.near n m).trans l }

def iso (p : Partial h 𝒰 K e M M') (i : M' ≅ M'') : Partial h 𝒰 K e M M'' where
  app c := p.app c ≫ i.hom.app c
  comm a b x := by rw [Category.assoc, ← i.hom.comm, reassoc_of% p.comm a b]
  near n m := by simpa [isoError_eq, len_congr (asIso (i.hom.app (n • h)))] using p.near n m

def comp (p : Partial h 𝒰 K e M M') (q : Partial h 𝒰 K η M' M'') : Partial h 𝒰 K (e + η) M M'' where
  app c := p.app c ≫ q.app c
  comm a b x := by rw [Category.assoc, q.comm a b, reassoc_of% p.comm a b]
  near n m := by have a := p.near n m; have b := q.near n m; rw [isoError_eq] at *; linarith [rank_sylvester (p.app (n • h)) (q.app _)]

def map {M M' : GrMod 𝒜 (Spaces V.R)} (p : Partial h 𝒰 K e M M') (J : Carry V U) : Partial h 𝒰 K (J.c * e) (M.map J.J) (M'.map J.J) where
  app c := J.J.map (p.app c)
  comm a b x := (J.J.map_comp ..).symm.trans ((J.J.congr_map (p.comm a b x)).trans (J.J.map_comp ..))
  near n m := by
    change isoError (J.J.map _) ≤ _
    grw [← p.near n m, isoError_eq, isoError_eq, J.rank_J, len_obj J.J, len_obj J.J]; linarith

theorem of_conj {Y Y'} (u : ∀ c : {c // IsUsed h 𝒰 K c}, Retract (M.obj c) Y) (v : ∀ c : {c // IsUsed h 𝒰 K c}, Retract (M'.obj c) Y') (i : Y ≅ Y')
    (eq : ∀ a b x, ((u a).r ≫ M.act _ _ x ≫ (u b).i) ≫ i.hom = i.hom ≫ (v a).r ≫ M'.act _ _ x ≫ (v b).i) : Nonempty (Partial h 𝒰 K 0 M M') := by
  classical
  refine ⟨fun c => if m : IsUsed h 𝒰 K c then (u ⟨c, m⟩).i ≫ i.hom ≫ (v ⟨c, m⟩).r else 0, fun a b x => ?_, fun n m => ?_⟩
  · simpa [a, b] using ((u ⟨_, a⟩).i ≫= eq ⟨_, a⟩ ⟨_, b⟩ x =≫ (v ⟨_, b⟩).r).symm
  have all c : IsIso ((u c).i ≫ i.hom ≫ (v c).r) := ⟨(v c).i ≫ i.inv ≫ (u c).r, by simpa using ((u c).i ≫= eq c c 1 =≫ (i.inv ≫ (u c).r)).symm,
    by simpa using ((v c).i ≫ i.inv) ≫= eq c c 1 =≫ (v c).r⟩
  rw [dite_eq_left (.row m), isoError_eq]
  linarith [rank_of_mono ((u ⟨_, .row m⟩).i ≫ i.hom ≫ (v ⟨_, .row m⟩).r), rank_of_epi ((u ⟨_, .row m⟩).i ≫ i.hom ≫ (v ⟨_, .row m⟩).r)]

end Partial

theorem finite_used (fin : 𝒰.Finite) : Finite {c // IsUsed h 𝒰 K c} :=
  Set.Finite.subset (t := {c | IsUsed h 𝒰 K c}) (((Icc 1 K).finite_toSet.image (· • h)).union ((Icc 1 K).finite_toSet.image2 (· • h + ·.u.g) fin)) fun
    | _, .row m => .inl ⟨_, m, rfl⟩
    | _, .chart m k => .inr ⟨_, m, _, k, rfl⟩

theorem exists_pencil [NeZero r] {D : Support A} {Q : 𝔸.Mod R} (q : D.Has Q) (pos : 0 ≤ e) (reg : ∀ n ∈ Icc 1 (numbers r).N, irreg Q (n • D.h) ≤ e) :
    ∃ X : Ops (Lift.Sym A) (Spaces R), Nonempty (D.Near X.e Q e) :=
  ⟨⟨(coh 0 Q).obj ((r + 1) • D.h) ⊞ (coh 0 Q).obj ((numbers r).b • D.h), fun
    | .row => biprod.snd ≫ biprod.inr
    | .sec x => biprod.fst ≫ (coh 0 Q).act _ _ x ≫ biprod.inr
    | .frac f => biprod.fst ≫ (cohMap (Lift.frac f Q)).app _ ≫ biprod.inl⟩,
    ⟨biprod.fst, biprod.snd, q, reg, by simp, by simp, fun f m => by simp [q.inv.frac_act m], by simpa [len_cokernel, rank_of_epi], by simpa [-rank_epi_comp]⟩⟩

end

theorem exists_exact (r : ℕ) [NeZero r] : ∃ K ≥ (numbers r).N + r + 1, ∃ C ≥ 0, ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B]
    [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} (p : Lift.Worlds.Part A) {V U : Values} {F : 𝔸.Mod V.R} {Q : 𝔸.Mod U.R}
    {X N N' M M' Z e η} {π : X ⟶ N} {π' : N ⟶ N'} {κ : NNReal}, Presents p.D.h p.D.charts K e π π' M M' → Epi π.f → Epi π'.f → 0 < κ → κ * η ≤ e →
      Partial p.D.h p.D.charts K e M (coh 0 F) → Partial p.D.h p.D.charts K η Z (coh 0 Q) →
      (∀ᶠ W : LimitModel in valueSystemUltrafilter, Nonempty (Partial p.D.h p.D.charts K 0 (M'.map (W.J V 1)) (Z.map (W.J U κ)))) → p.D.Has F → p.D.Has Q →
      (∀ n ∈ Icc 1 K, irreg F (n • p.D.h) ≤ e ∧ irreg Q (n • p.D.h) ≤ η) → |p.family.limit.c V N - p.family.limit.c V N' - κ * p.expectedLength Q| ≤ C * e := by
  obtain ⟨K, far, C, C0, h⟩ := exists_lengths r
  have huge := Lift.huge_pos (r := r)
  refine ⟨K, far, 2 * (C + Lift.huge r), by positivity, ?_⟩
  intro G B S _ _ _ _ _ _ 𝒜 _ 𝔸 A p V U F Q X N N' M M' Z e η π π' κ P _ _ pos small u v alike f q reg
  have e0 := (isoError_parts (u.near _ P.mem.1)).2.2
  obtain ⟨Y, ⟨near⟩⟩ := exists_pencil q (isoError_parts (v.near _ P.mem.1)).2.2 fun n m => (reg n (Icc_subset_Icc_right (by omega) m)).2
  have key : |p.family.limit.c V N - p.family.limit.c V N' - κ * p.family.limit.c U Y| ≤ C * (e + e) + Lift.huge r * (κ * η) := by
    refine le_of_tendsto (((p.family.tendsto_one V N).sub (p.family.tendsto_one V N')).sub (p.family.tendsto U κ Y)).abs ?_
    filter_upwards [eventually_copy F, eventually_copy Q κ, alike] with W a b ⟨same⟩
    replace P : Presents _ _ _ (e + e) ((W.ops V 1).map π) ((W.ops V 1).map π') _ _ := (P.map (W.J V 1) (fun f => by rw [Carry.rank_J, a.unit]; simp) _ _).push
      (((u.map _).iso (a.rows 0).some).mono (by simp [a.unit])) (((same.comp (v.map _)).iso (b.rows 0).some).mono (by simpa [b.unit]))
    exact (abs_sub_le ..).trans (add_le_add (h { A, c := { R := W.U.R } } p.D ((Ops.forget _ _).epi_of_epi_map ((W.J V 1).map_epi π.f))
      ((Ops.forget _ _).epi_of_epi_map ((W.J V 1).map_epi π'.f)) P (p.test W.U) (a.has f) (b.has q) fun n m =>
        ⟨(a.irreg _).trans_le (by grw [(reg n m).1]; simpa), (b.irreg _).trans_le (by grw [(reg n m).2, small]; simpa)⟩)
      ((abs_sub_comm ..).trans_le ((b.near near).abs_le (p.test W.U))))
  grw [abs_sub_le _ (κ * p.family.limit.c U Y), key, ← mul_sub, abs_mul, p.abs_le near, NNReal.abs_eq]
  linarith [mul_le_mul_of_nonneg_left small huge.le]

end FormsAsCovers.Summit.Far.Subquotient₃
