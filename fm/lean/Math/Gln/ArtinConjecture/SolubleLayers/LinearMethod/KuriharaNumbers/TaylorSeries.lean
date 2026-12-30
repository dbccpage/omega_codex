import Gln.ArtinConjecture.SolubleLayers.LinearMethod.KuriharaNumbers.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.NormRelationExpansion
noncomputable section
namespace ArtinSoluble.L.KuriharaNumbers
open Function
variable {p : ℕ} [Fact p.Prime] {B : Base p} {L L' : LimitField p} [B.Over L.toSubgroup] [B.Over L'.toSubgroup]
  {Λ R R' ι κ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [CommRing R] [CommRing R']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]

theorem exists_taylor {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (E : Edge p G)
    (F : G →ₜ* Multiplicative (ι → ℤ_[p])) (hF : ∀ d ∈ E.D, F d = 1) (s : Surjective F) :
    ∃ Φ : E.𝔸 Λ →+* MvPowerSeries ι (E.𝔸 Λ), (∀ a, (Φ a).constantCoeff = a) ∧ (∀ a : Λ, Φ (algebraMap Λ _ a) = .C (algebraMap Λ _ a)) ∧
      ∀ g (n : ι → ℕ), F g = .ofAdd (fun i => (n i : ℤ_[p])) → Φ (E.univ Λ g) = .C (E.univ Λ g).1 * ∏ i, (1 + .X i) ^ n i := open Iwasawa MvPowerSeries in by
  obtain ⟨f, f1, f2, f3⟩ : ∃ f : Iwasawa Λ G →+* MvPowerSeries ι (Iwasawa Λ G), (∀ a, constantCoeff (f a) = a) ∧
      (∀ a : Λ, f (algebraMap Λ _ a) = MvPowerSeries.C (algebraMap Λ _ a)) ∧
      ∀ g (n : ι → ℕ), F g = .ofAdd (fun i => (n i : ℤ_[p])) → f (of Λ g) = MvPowerSeries.C (of Λ g) * ∏ i, (1 + X i) ^ n i := by
    let H := Multiplicative (ι → ℤ_[p])
    let γ := (ContinuousMonoidHom.id G).prod F
    let Φ := coords (p := p) (Iwasawa Λ G) (ContinuousMulEquiv.refl H)
    have hΦ : ∀ r, Φ (algebraMap (Iwasawa Λ G) _ r) = MvPowerSeries.C r := Φ.commutes
    obtain ⟨f, hf⟩ : ∃ f : Iwasawa Λ G →+* MvPowerSeries ι (Iwasawa Λ G), ∀ r, f r = Φ (prodEquiv Λ G H (push Λ γ r)) :=
      ⟨Φ.toRingEquiv.toRingHom.comp ((prodEquiv Λ G H).toRingEquiv.toRingHom.comp (push Λ γ).toRingHom), fun _ => rfl⟩
    refine ⟨f, fun r => ?_, fun x => ?_, fun g n e => ?_⟩
    · rw [hf, constantCoeff_coords]
      have k : RingHom.ker (push Λ (ContinuousMonoidHom.fst G H)) ≤
          RingHom.ker ((aug (Iwasawa Λ G) H).toRingHom.comp (prodEquiv Λ G H).toRingEquiv.toRingHom) := by
        rw [ker_push, augIdeal, Ideal.span_le]
        rintro _ ⟨x, hx : x.1 = 1, rfl⟩
        simp [hx]
      have := @k (push Λ γ r - push Λ (.inl G H) r) (by rw [RingHom.mem_ker, map_sub, push_push, push_push, sub_eq_zero]; rfl)
      simpa [prodEquiv_push_inl, sub_eq_zero] using this
    · rw [hf, AlgHom.commutes, AlgEquiv.commutes, Iwasawa.algebraMap_apply (A := Iwasawa Λ G), hΦ]
    · have : F g = ∏ i, (ContinuousMulEquiv.refl H).symm (.ofAdd (Pi.single i 1)) ^ n i :=
        e.trans (show (fun i => (n i : ℤ_[p])) = ∑ i, n i • Pi.single i 1 by ext; simp [Pi.single_apply])
      rw [hf, push_of, prodEquiv_of, show γ g = (g, F g) from rfl, map_mul, hΦ, this]
      simp only [map_prod, map_pow]
      exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [coords_of_basis])
  obtain ⟨Φ, h⟩ := Bdry.exists_lift (I := E.I Λ) (T := E.T Λ) ((E.𝕀 Λ).comap (constantCoeff (σ := ι))) ((MvPowerSeries.map (algebraMap _ _)).comp f)
    (Ideal.map_le_iff_le_comap.2 fun a m => by
      simp only [Ideal.mem_comap, RingHom.comp_apply, constantCoeff_map, f1]; exact Ideal.mem_map_of_mem _ m)
    (by rw [isUnit_iff_constantCoeff, RingHom.comp_apply, constantCoeff_map, f1]; exact Bdry.isUnit_T _ _)
  exact ⟨Φ, RingHom.congr_fun (Bdry.hom_ext (E.𝕀 Λ) (F := .id _) (F' := constantCoeff.comp Φ)
    (fun _ m => Ideal.mem_map_of_mem _ m) fun a => by simp [h, f1]).symm,
    fun a => by rw [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G), h, RingHom.comp_apply, f2, map_C], fun g n e => by simp [h, f3 g n e]⟩

variable {θ : Sys B L Λ} {S : Set (Place p)} {T : KuriharaLevel L} {Q : ι → Marked p} {x : BoundaryTwist B L Λ R}

theorem IsTame.mono (h : IsTame T Q) {T'} (le : T ≤ T') : IsTame T' Q := 
  let ⟨F, a⟩ := h; ⟨F.comp (Cl.map le_rfl (show T.S ⊆ T'.S from le)), by simpa only [ContinuousMonoidHom.comp_toFun, System.map_cl] using a⟩

theorem IsTame.coord (h : IsTame T Q) (k : ι ⊕ ι) : ∃ a : Cl L.toSubgroup T.S →ₜ* Multiplicative ℤ_[p],
    a (cl L T.S (k.elim (Q · |>.τ) (Q · |>.φ))) = .ofAdd 1 ∧ (∀ j ≠ k, a (cl L T.S (j.elim (Q · |>.τ) (Q · |>.φ))) = 1) ∧
      ∀ w ∈ pPlaces p, ∀ g : L.toSubgroup, g.1 ∈ w.D → a (toCl _ _ g) = 1 := by
  obtain ⟨F, F0, hF⟩ := h
  have e (k : ι ⊕ ι) : F (cl L T.S (k.elim (Q · |>.τ) (Q · |>.φ))) = .ofAdd (Pi.single k 1) := by cases k; exacts [(hF _).1, (hF _).2]
  obtain ⟨π, hπ⟩ : ∃ π : Cl L.toSubgroup T.S →ₜ* Multiplicative ℤ_[p], ∀ x, π x = .ofAdd ((F x).toAdd k) :=
    ⟨⟨⟨⟨fun x => .ofAdd ((F x).toAdd k), by simp⟩, fun x y => by simp⟩, IsFiniteZpModule.continuous (p := p) _⟩, fun _ => rfl⟩
  exact ⟨π, by simp [hπ, e], fun j hj => by simp [hπ, e, hj.symm], fun w hw g hg => by rw [hπ, ← cl_coe, F0 w hw g hg g.2]; rfl⟩



theorem IsTame.exists_arc (h : IsTame T Q) (le : x.T ≤ T) (mem : ∀ i, (Q i).w ∈ T.S) (a b : ι → R) : ∃ f, x.IsArc ⟨T, f⟩ Q a b := open PowerSeries in by
  obtain ⟨F, F1, F2, F3⟩ : ∃ F : Rg B Λ T →+* PowerSeries R, (∀ r, constantCoeff (F r) = x.f (lower le r)) ∧
      (∀ c : Λ, F (algebraMap _ _ c) = PowerSeries.C (x.f (lower le (algebraMap _ _ c)))) ∧
      ∀ j : ι ⊕ ι, F ((Fam.edge B L T.S).univ Λ (cl L T.S (j.elim (Q · |>.τ) (Q · |>.φ)))) =
        PowerSeries.C (x.f (lower le ((Fam.edge B L T.S).univ Λ (cl L T.S (j.elim (Q · |>.τ) (Q · |>.φ)))))) * (1 + PowerSeries.C (j.elim a (-b)) * X) :=
    Lead.exists_deformation (g := fun j : ι ⊕ ι => cl L T.S (j.elim (Q · |>.τ) (Q · |>.φ))) (fun k => (h.coord k).imp fun _ e => ⟨e.1, e.2.1⟩) (x.f.comp (lower le))
      (fun j => (PowerSeries.C (j.elim a (-b)) * X : PowerSeries R)) fun j => (by simp : constantCoeff (PowerSeries.C (j.elim a (-b)) * X) = 0)
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Edge.coe_univ] at F3
  simp only [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ (Cl L.toSubgroup T.S)) (Rg B Λ T)] at F2
  exact ⟨F, le, mem, F1, by simp [BoundaryTwist.iwasawaTwist, F1], by simp [BoundaryTwist.iwasawaTwist, F2], by simp [BoundaryTwist.iwasawaTwist, F3.1], by simp [BoundaryTwist.iwasawaTwist, F3.2]⟩

theorem Sys.NormRel.base (h : θ.NormRel S) : θ.base.NormRel S := ⟨h.level, h.H_smul, by simp⟩

theorem Sys.NormRel.mono (h : θ.NormRel S) (le : S ⊆ T.S) : θ.NormRel T.S := 
  ⟨T.level, fun w n => h.H_smul w (n <| le ·), fun U V l m => h.lower_eq U V l (le.trans m)⟩

abbrev KuriharaLevel.lev (T : KuriharaLevel L) : Fix.Lev L := ⟨T.S, T.level⟩

def Sys.toLead (θ : Sys B L Λ) : Lead.Sys (Lead.full L) B Λ := ⟨fun T => θ.meas ⟨T.S, T.level⟩, θ.H, .univ⟩

theorem full_ι (T : KuriharaLevel L) (a) : (Lead.full L).ι B Λ T.lev a = algebraMap _ (Rg B Λ T) a :=
  congrArg (algebraMap _ (Rg B Λ T)) (Iwasawa.push_id a)

theorem Sys.NormRel.toLead (h : θ.NormRel S) : θ.toLead.Norm ⟨S, h.level⟩ := ⟨h.H_smul, fun T U l m _ w hw e φ hφ => by
  have := h.lower_eq ⟨T.S, T.level⟩ ⟨U.S, U.level⟩ l m w hw e φ hφ
  rw [System.euler, ← Polynomial.aeval_algebraMap_apply] at this
  exact this⟩



theorem Sys.NormRel.val_raise (h : θ.NormRel x.T.S) (le : x.T ≤ T) : θ.val (x.raise le) = θ.eul x (T.S \ x.T.S) * θ.val x := 
  (congrArg x.f ((h.toLead.lower_eq (T := T.lev) le (Set.subset_univ _)).trans
    (congrArg (fun r : Rg B Λ x.T => r * θ.meas x.T) (full_ι x.T _)))).trans (map_mul _ _ _)

theorem Sys.NormRel.exists_form (h : θ.NormRel S) (le : S ⊆ T.S) (deep : ∀ i, (Q i).IsDeep L) (mem : ∀ i, (Q i).w ∈ T.S \ S)
    (inj : ∀ i j, ∀ g ∈ L, g • (Q i).w = (Q j).w → i = j) (t : IsTame T Q) :
    ∃ c, θ.meas T = Expansion.form c (fun i => algebraMap _ _ (Iwasawa.of Λ (cl L T.S (Q i).τ) - 1))
      fun i => algebraMap _ _ (θ.base.euler T.S (Q i).w (Q i).φ) := by
  simp only [System.euler, ← Polynomial.aeval_algebraMap_apply, map_sub, map_one]
  exact h.toLead.exists_form (T := T.lev) le (Set.subset_univ _) ⟨deep, fun i => (mem i).2, inj⟩ (fun i => (mem i).1) fun i =>
    (t.coord (.inl i)).imp fun _ e => ⟨e.1, fun j n => e.2.1 (.inl j) (by simpa), fun j => e.2.1 (.inr j) (by simp), e.2.2⟩

end ArtinSoluble.L.KuriharaNumbers
