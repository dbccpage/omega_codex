import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.Hypotheses
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SufficientSets.DirectedSystem
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Bundles.Main

namespace ArtinSoluble.R
open Setting ArtinSoluble.Cech
variable {p : ℕ} [Fact p.Prime] {D : Setting p}

namespace Setting.Cover
variable {X : SliceRing p D.d} [X.Principal] (K : D.Cover X 5)

noncomputable def lift (i : Fin 5) : Iwasawa X.Λ D.Γ := ((X.reduction D.Γ).surj (K.f i)).choose

theorem π_lift (i) : (X.reduction D.Γ).π (K.lift i) = K.f i := ((X.reduction D.Γ).surj (K.f i)).choose_spec

theorem onFace_iff (I : Face) (y : D.Pt X) :
    (∀ t ∈ mon K.lift I, (X.reduction D.Γ).π t ∉ y.asIdeal) ↔ ∀ i ∈ I.set, K.f i ∉ y.asIdeal := by
  simp only [← K.π_lift]
  exact mon_le (T := y.asIdeal.primeCompl.comap (X.reduction D.Γ).π) K.lift

end Setting.Cover

structure Slice.Bundles (X : Slice D) [X.Principal] where
  W : Option Bool → Bundle (algebraMap X.Λ (Iwasawa X.Λ D.Γ) X.u) D.Probe D.GK
  W_le : ∀ t, W (some t) ≤ W none
  splitOn : ∀ {L B : D.Layer} {Q} {T : Submonoid (Iwasawa X.Λ D.Γ)} o, L.HasBottom X.n B → L.Splits Q →
    (∀ y : D.Pt X.toSliceRing, (∀ t ∈ T, (X.reduction D.Γ).π t ∉ y.asIdeal) → B.Sufficient y Q) → (W o).SplitOn B.sub L.sub Q T
  enlargeOn : ∀ {L B : D.Layer} {Q Q'} {T : Submonoid (Iwasawa X.Λ D.Γ)} o, L.HasBottom X.n B → L.Splits Q' → Q ⊆ Q' →
    (∀ t ∈ T, (X.reduction D.Γ).π t ≠ 0) → (∀ y : D.Pt X.toSliceRing, (∀ t ∈ T, (X.reduction D.Γ).π t ∉ y.asIdeal) →
      B.Sufficient y Q ∧ ∀ q ∈ Q', D.Simple y q) → (W o).EnlargeOn L.sub Q Q' T

namespace Slice.Bundles
variable {X : Slice D} [X.Principal] (C : X.Bundles) (K : D.Cover X.toSliceRing 5)

@[reducible] noncomputable def glue :
    Glue.Family D.Probe D.GK (K.probing X.n).Stage (algebraMap X.Λ (Iwasawa X.Λ D.Γ) X.u) K.lift where
  W := C.W
  le := C.W_le
  N a := a.L.L.sub
  Q a := a.Q
  A a i := {q | q.chosen = q ∧ q.w.Split D.K a.L.L.U ∧ ∀ y : D.Pt X.toSliceRing, K.f i ∉ y.asIdeal → D.Simple y q}
  antiN _ _ h _ hg := h.1 hg
  monoQ _ _ h := h.2
  antiA _ _ h _ _ hq := ⟨hq.1, fun _ hg => h.1 (hq.2.1 hg), hq.2.2⟩
  sub a i q hq := ⟨a.good.chosen i q hq, (a.good.splits_apply i).split q hq, fun y hy => (a.good.suff i y hy).simple q hq⟩
  enlarge w a I Q₁ Q₂ := by
    rintro ⟨i, hi, h1⟩ h2 hA
    obtain ⟨B, hB⟩ := a.L.adm
    choose j hj hA using hA
    have hs : a.L.L.Splits Q₂ := Layer.splits_of_chosen (fun q h => (hA q h).1) fun q h => (hA q h).2.1
    refine C.enlargeOn w hB hs h2 ((K.onFace_iff I ⊥).2 fun i _ => K.f_ne_zero i) fun y hy => ?_
    rw [K.onFace_iff] at hy
    have sim q h := (hA q h).2.2 y (hy _ (hj q h))
    exact ⟨((a.good.suff i y (hy i hi)).mono h1 (hs.subset h2) fun q h => sim q (h2 h)).of_le hB.le, sim⟩

theorem glue_hyp [D.Strict] (lam : ℤ_[p]ˣ) : Glue.Family.Hyp (F := D.frame X.n lam) (C.glue K) p where
  N_eq _ := rfl
  Q_eq _ _ h := h
  normal L := (inferInstance : L.L.sub.Normal)
  exists_bot L := L.adm.elim fun B h => ⟨⟨B, B, h.bottom.hasBottom⟩, h⟩
  bot_le h := h.le
  bot_bot h := h.bottom.hasBottom
  pow_mem {B L} _ g hg := L.L.exists_pow_toGal_eq_one.imp fun _ h =>
    L.L.toGal_eq_one.1 ((map_pow _ _ _).trans (h g (B.L.le_Kω hg)))
  split w a B hB I := by
    have mem q := Glue.Datum.mem_faceIndexUnion (a := (C.glue K).datum w a) (I := I) (q := q)
    have hs : a.L.L.Splits (((C.glue K).datum w a).faceIndexUnion I) := a.good.splits.subset fun q h =>
      Finset.mem_biUnion.2 (((mem q).1 h).imp fun i h => ⟨Finset.mem_univ i, h.2⟩)
    obtain ⟨i, hi⟩ := I.nonempty
    refine C.splitOn w hB hs fun y hy => ?_
    rw [K.onFace_iff] at hy
    exact ((a.good.suff i y (hy i hi)).mono (fun q h => (mem q).2 ⟨i, hi, h⟩) hs fun q h =>
      ((mem q).1 h).elim fun j h => (a.good.suff j y (hy j h.1)).simple q h.2).of_le hB.le

end Slice.Bundles

namespace Slice.LagrangianModules
variable {X : Slice D} [X.Principal] (C : X.LagrangianModules) (K : D.Cover X.toSliceRing 5)

noncomputable abbrev bundles : X.Bundles := ⟨C.W, C.W_le, C.splitOn, C.enlargeOn⟩

noncomputable abbrev glue := C.bundles.glue K

theorem glue_hyp (lam : ℤ_[p]ˣ) : Glue.Family.Hyp (F := D.frame X.n lam) (C.glue K) p := C.bundles.glue_hyp K lam

end Slice.LagrangianModules
end ArtinSoluble.R
