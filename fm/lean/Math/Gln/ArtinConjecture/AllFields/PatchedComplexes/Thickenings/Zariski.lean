import Gln.ArtinConjecture.AllFields.PatchedComplexes.Thickenings.FreeIdeal
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.Continuation
namespace ArtinAllFields.CyclicPatchedModules.Thickenings
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O R B : Type} [CommRing O] [IsCoef p O] [CommRing R] [CommRing B]
  {Pa : Patched E O} {Th : Theory E O}

def Under (𝔭 X : Ideal B) (g : B →+* R) : Prop := X ≤ RingHom.ker g ∧ ∀ s ∉ 𝔭, IsUnit (g s)

theorem under_quot [IsLocalRing R] {𝔭 : Ideal B} (X : Ideal B) (g : B →+* R) (le : (maximalIdeal R).comap g ≤ 𝔭) :
    Under 𝔭 X ((Ideal.Quotient.mk (X.map g)).comp g) :=
  ⟨fun _ m => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem g m), fun s m => (show IsUnit (g s) from not_not.1 (mt (@le s) m)).map (Ideal.Quotient.mk (X.map g))⟩

variable (H : IsReal Pa Th)
include H

section
variable [IsNoetherianRing B] [FFinite p B] {𝔭 X : Ideal B} [𝔭.IsPrime] {k : ℕ} {z : List (S.LevelClassGroup → S.𝔸 O k)} {y : (ℕ → S.𝔸 O (n + 2)) →+* B}
  {w : ℕ → List (S.LevelClassGroup → S.𝔸 O (n + 2))} (h : Pa.IsGoodPt z (fun _ => true) (.id _) ((algebraMap B (Localization.AtPrime 𝔭)).comp y))
  (hw : Pa.IsMoveWord z (fun _ => true) (.id _) ((algebraMap B (Localization.AtPrime 𝔭)).comp y) w)
include h hw

theorem good_at [IsLocalRing R] (g : B →+* R) (cen : (maximalIdeal R).comap g = 𝔭) :
    Pa.IsGoodPt z (fun _ => true) (.id _) (g.comp y) ∧ Pa.IsMoveWord z (fun _ => true) (.id _) (g.comp y) w := by
  obtain ⟨u, rfl⟩ : ∃ u : Localization.AtPrime 𝔭 →+* R, u.comp (algebraMap B _) = g :=
    ⟨_, IsLocalization.lift_comp (M := 𝔭.primeCompl) fun s => not_not.1 fun m => s.2 (cen.le m)⟩
  have : IsLocalHom u := ((local_hom_TFAE u).out 1 3).2 (by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]; exact Ideal.map_le_iff_le_comap.2 cen.ge)
  obtain ⟨𝔰, a, b⟩ := h.ultra
  obtain ⟨a, b⟩ := H.imports.isGoodPt_map (e := fun _ => true) u h.large h.pos a b
  exact ⟨a.2 h, (b w).2 hw⟩

theorem exists_ideal (le : X ≤ 𝔭) (nil : (eisFrom S _ O k).map (base y) ≤ X.radical) : ∃ Z : Ideal B,
    ∀ {R : Type} [CommRing R] (g : B →+* R), Under 𝔭 X g → OperatorCalculus.ideal (g.comp y) (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) = Z.map g ∧
      OperatorCalculus.Cuts (g.comp y) (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) ∧
      ∀ [IsLocalRing R], 𝔭 ≤ X.radical → S.IsSeedPt (𝔭.comap (base y)) → S.Near ((base y).map g) → Th.T ((base y).map g) = Z.map g := by
  obtain ⟨A, _, _, _, _, u, cen, ker, ext, lift⟩ : ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A) (_ : FFinite p A) (u : B →+* A),
      (maximalIdeal A).comap u = 𝔭 ∧ X.map u = ⊥ ∧ Function.Surjective (Ideal.map u) ∧
        ∀ {R : Type} [CommRing R] (g : B →+* R), Under 𝔭 X g → ∃ v : A →+* R, v.comp u = g := by
    let i := algebraMap B (Localization.AtPrime 𝔭)
    obtain ⟨l, _⟩ := quot_local ((Ideal.map_mono (f := i) le).trans Localization.AtPrime.map_eq_maximalIdeal.le)
    refine ⟨_ ⧸ X.map i, inferInstance, l, inferInstance, inferInstance, (Ideal.Quotient.mk _).comp i, ?_, ?_, fun J => ?_, fun g k => ?_⟩
    · rw [← Ideal.comap_comap, maximalIdeal_comap (Ideal.Quotient.mk (X.map i))]; exact Localization.AtPrime.comap_maximalIdeal
    · rw [← Ideal.map_map, Ideal.map_quotient_self]
    · obtain ⟨J, rfl⟩ := Ideal.map_surjective_of_surjective _ Ideal.Quotient.mk_surjective J
      exact ⟨J.comap i, by rw [← Ideal.map_map]; exact congrArg _ (IsLocalization.map_comap 𝔭.primeCompl _ J)⟩
    obtain ⟨v, rfl⟩ : ∃ v : _ →+* _, v.comp i = g := ⟨_, IsLocalization.lift_comp (M := 𝔭.primeCompl) fun s => k.2 s s.2⟩
    exact ⟨Ideal.Quotient.lift _ v ((Ideal.map_le_iff_le_comap (K := RingHom.ker v)).2 k.1), rfl⟩
  have np {J : Ideal (S.𝔸 O (n + 2))} (le : J.map (base y) ≤ X.radical) : IsNilpotent (J.map (base (u.comp y))) :=
    (Ideal.exists_pow_le_of_le_radical_of_fg le (IsNoetherian.noetherian _)).imp fun m k => by
      have := Ideal.map_mono (f := u) k
      rwa [ker, Ideal.map_pow, Ideal.map_map, le_bot_iff] at this
  obtain ⟨gd, wd⟩ := good_at H h hw u cen
  have cut := (gd.cuts H.imports wd (by rw [Pt.pull_id]; exact np nil)).1
  obtain ⟨Z, e⟩ := ext (OperatorCalculus.ideal (u.comp y) (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)))
  refine ⟨Z, fun g un => ?_⟩
  obtain ⟨v, rfl⟩ := lift g un
  rw [← Ideal.map_map, e]
  refine ⟨cut.ideal_map v, cut.map v, fun rad seed near => ?_⟩
  have N : S.Nil (base (u.comp y)) := ⟨by rw [← cen] at seed; exact seed,
    (np ((Ideal.map_le_iff_le_comap.2 seed.eis_le).trans rad)).imp fun m e => (Ideal.map_eq_bot_iff_le_ker _).1 ((Ideal.map_pow ..).trans e)⟩
  rw [(gd.at_seed H.imports wd N).1]
  exact ((H.partI.atLevel h.large _).T_map _ v (.of_nilpotent N.seed N.nil.choose_spec) near).trans (congrArg _ (H.gives.T_eq h.large _ N))

variable [IsCNL R] (g : B →+* R) (cen : (maximalIdeal R).comap g = 𝔭)
include cen

theorem ideal_quot (le : X ≤ 𝔭) (nil : (eisFrom S _ O k).map (base y) ≤ X.radical) :
    OperatorCalculus.ideal (((Ideal.Quotient.mk (X.map g)).comp g).comp y) (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) =
      (Pa.movedModuleIdeal z (fun _ => true) (.id _) (g.comp y)).map (Ideal.Quotient.mk _) := by
  obtain ⟨gd, wd⟩ := good_at H h hw g cen
  obtain ⟨v, df⟩ := gd.defines H.imports wd
  obtain ⟨Z, hZ⟩ := exists_ideal H h hw le nil
  have cut := (hZ _ (under_quot X g cen.le)).2.1
  obtain ⟨_, _⟩ := quot_local (Ideal.map_le_iff_le_comap.2 (le.trans cen.ge))
  have l := map_maximalIdeal_le (Ideal.Quotient.mk (X.map g))
  have e (m : ℕ) := sup_eq ((cut.ideal_map _).symm.trans (df _ ((Ideal.Quotient.mk ((maximalIdeal R).map (Ideal.Quotient.mk (X.map g)) ^ (m + 1))).comp
    (Ideal.Quotient.mk _)) ⟨m + 1, by rw [← Ideal.map_map]; exact (Ideal.map_pow ..).symm.trans (Ideal.map_quotient_self _)⟩ |>.2.1.trans (Ideal.map_map ..).symm))
  exact le_antisymm (fun x m => krull l fun k => (e k).le (Ideal.mem_sup_left m)) fun x m => krull l fun k => (e k).ge (Ideal.mem_sup_left m)

theorem movedModuleIdeal_of_initialPoint (seed : S.IsSeedPt (𝔭.comap (base y))) : Pa.movedModuleIdeal z (fun _ => true) (.id _) (g.comp y) = Th.T ((base y).map g) := by
  have l := Ideal.map_le_iff_le_comap.2 cen.ge
  have near : S.Near ((base y).map g) := .of_complete (by rw [← cen] at seed; exact seed)
  suffices e : ∀ m : ℕ, Pa.movedModuleIdeal z (fun _ => true) (.id _) (g.comp y) ⊔ 𝔭.map g ^ (m + 1) = Th.T ((base y).map g) ⊔ 𝔭.map g ^ (m + 1) from
    le_antisymm (fun x m => krull l fun k => (e k).le (Ideal.mem_sup_left m)) fun x m => krull l fun k => (e k).ge (Ideal.mem_sup_left m)
  intro m
  have le : 𝔭 ^ (m + 1) ≤ 𝔭 := Ideal.pow_le_self m.succ_ne_zero
  have rad : 𝔭 ≤ (𝔭 ^ (m + 1)).radical := fun x h => ⟨_, Ideal.pow_mem_pow h _⟩
  have nil : (eisFrom S _ O k).map (base y) ≤ _ :=
    (Ideal.map_le_iff_le_comap.2 (le_trans (sup_le_sup_left (iSup₂_le_iSup _ _) _) seed.eis_le)).trans rad
  obtain ⟨Z, hZ⟩ := exists_ideal H h hw le nil
  obtain ⟨_, _⟩ := quot_local ((Ideal.map_mono le).trans l)
  obtain ⟨a, -, b⟩ := hZ _ (under_quot _ g cen.le)
  have near' := near.map_finite (.of_surjective _ (Ideal.Quotient.mk_surjective (I := (𝔭 ^ (m + 1)).map g)))
  rw [← Ideal.map_pow]
  refine sup_eq ?_
  rw [← ideal_quot H h hw g cen le nil, a, ← b rad seed near']
  exact (H.partI.atLevel h.large _).T_map _ _ near near'
end

theorem exists_pair {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 𝔥 c} (a : At Pa σ 𝔤 c) (g₁ : σ.eis.Good 𝔤) (g₂ : σ.eis.Good 𝔥)
    (seed : S.IsSeedPt ((𝔥.comap σ.π).comap σ.δ)) [IsCNL R] (f : σ.B →+* R) (cen : (maximalIdeal R).comap f = 𝔥.comap σ.π) {X 𝔢 : Ideal σ.B}
    (nil : (eisFrom S _ O (j + 1)).map σ.δ ≤ X.radical) (le : X ≤ 𝔢) (l₁ : 𝔢 ≤ 𝔤.comap σ.π) (l₂ : 𝔢 ≤ 𝔥.comap σ.π) :
    ∃ Z Z' : Ideal σ.B, a.T (fun _ => true) (n + 2) ⊔ X.map a.f = Z.map a.f ∧ Th.T (σ.δ.map f) ⊔ X.map f = Z'.map f ∧
      ∀ {C : Type} [CommRing C] [IsLocalRing C] (u : σ.B →+* C), (maximalIdeal C).comap u ≤ 𝔢 → Z.map u = Z'.map u := by
  have := g₁.prime; have := g₂.prime
  have : FFinite p σ.B := .of_completeNoetherianLocal _ _
  have h₁ := a.isGoodPt H (fun _ => true) (algebraMap _ (Localization.AtPrime (𝔤.comap σ.π))) g₁ Localization.AtPrime.comap_maximalIdeal
  have h₂ := a.isGoodPt H (fun _ => true) (algebraMap _ (Localization.AtPrime (𝔥.comap σ.π))) g₂ Localization.AtPrime.comap_maximalIdeal
  obtain ⟨w, w₁, w₂, -⟩ := h₁.exists_word H.imports h₂ a.sec
  rw [← a.base_eq] at nil seed ⊢
  obtain ⟨Z, z₁⟩ := exists_ideal H h₁ w₁ (le.trans l₁) nil
  obtain ⟨Z', z₂⟩ := exists_ideal H h₂ w₂ (le.trans l₂) nil
  have hd : head S (n + 2) (n + 2) = .id _ := ContinuousMonoidHom.ext fun t => funext fun i => dif_pos i.2
  refine ⟨Z ⊔ X, Z' ⊔ X, ?_, ?_, fun u l => ?_⟩ <;> simp only [Ideal.map_sup] <;> refine sup_eq ?_
  · rw [At.T, hd, ← ideal_quot H h₁ w₁ a.f a.centre (le.trans l₁) nil, Ideal.map_map]
    exact (z₁ _ (under_quot _ _ a.centre.le)).1
  · rw [← movedModuleIdeal_of_initialPoint H h₂ w₂ f cen seed, ← ideal_quot H h₂ w₂ f cen (le.trans l₂) nil, Ideal.map_map]
    exact (z₂ _ (under_quot _ _ cen.le)).1
  rw [Ideal.map_map, Ideal.map_map, ← (z₁ _ (under_quot _ _ (l.trans l₁))).1, (z₂ _ (under_quot _ _ (l.trans l₂))).1]

end ArtinAllFields.CyclicPatchedModules.Thickenings
