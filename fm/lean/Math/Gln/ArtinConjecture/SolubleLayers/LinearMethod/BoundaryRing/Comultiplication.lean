import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.QuotientGroups
open Filter IsLocalRing Function
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L.Edge
open Iwasawa
variable {p : ℕ} [hp : Fact p.Prime] {G H Λ R : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H]
  [IsFiniteZpModule p H] [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [CommRing R] (E : Edge p G) {E' : Edge p H} {φ : G →ₜ* H}

section
variable {A : Type} [CommRing A] [PComplete p A] [PComplete p R]

theorem iwasawa_hom_ext (J : Ideal R) [IsAdicComplete J R] (hJ : (p : R) ∈ J) {F F' : Iwasawa A G →+* Iwasawa R H}
    (h : ∀ g, aug R H (F' (Iwasawa.of A g)) - 1 ∈ J) (hA : ∀ a, F (algebraMap A _ a) = F' (algebraMap A _ a))
    (hG : ∀ g, F (Iwasawa.of A g) = F' (Iwasawa.of A g)) (x) : F x = F' x :=
  have := Iwasawa.isAdicComplete (G := H) J hJ
  DFunLike.congr_fun (ringHom_ext' (p := p) (adicIdeal H J) ((mem_adicIdeal J _).2 (by simpa))
    (fun g => (mem_adicIdeal J _).2 (by simpa using h g)) (fun a => (hA a).symm) fun g => (hG g).symm).symm x

variable (A G) in
def comul₀ : Iwasawa A G →+* Iwasawa (Iwasawa A G) G := (prodEquiv A G G).toRingHom.comp (push A (.diag G)).toRingHom

@[simp] theorem comul₀_of (g : G) : comul₀ G A (Iwasawa.of A g) = algebraMap _ _ (Iwasawa.of A g) * Iwasawa.of _ g := by
  simp [comul₀, prodEquiv_of (p := p)]
@[simp] theorem comul₀_algebraMap (a : A) : comul₀ G A (algebraMap A _ a) = algebraMap _ _ (algebraMap A (Iwasawa A G) a) := by
  simp [comul₀, ← IsScalarTower.algebraMap_apply]

theorem aug_comul₀ (a : Iwasawa A G) : aug _ G (comul₀ G A a) = a :=
  DFunLike.congr_fun (ringHom_ext' (p := p) (pIdeal p A G) (F := .id _) (F' := (aug _ G).toRingHom.comp (comul₀ G A)) natCast_mem_pIdeal
    (of_sub_one_mem_adicIdeal _) (by simp) (by simp)).symm a
end

instance isAdicComplete_iwasawa : IsAdicComplete (adicIdeal H (E.𝕀 Λ)) (Iwasawa (E.𝔸 Λ) H) :=
  Iwasawa.isAdicComplete H (E.𝕀 Λ) (map_natCast (algebraMap (Iwasawa Λ G) (E.𝔸 Λ)) p ▸ Ideal.mem_map_of_mem _ (E.natCast_mem_I (Λ := Λ)))

variable (Λ) in
theorem exists_comul : ∃ F : E.𝔸 Λ →+* Iwasawa (E.𝔸 Λ) G, ∀ a, F (algebraMap _ _ a) = mapCoeff G (algebraMap _ _) (comul₀ G Λ a) := by
  refine Bdry.exists_lift (adicIdeal G (E.𝕀 Λ)) ((mapCoeff G (algebraMap _ _)).comp (comul₀ G Λ)) (Ideal.map_le_iff_le_comap.2 fun a h => ?_) ?_
  · rw [Ideal.mem_comap, mem_adicIdeal, RingHom.comp_apply, aug_mapCoeff, aug_comul₀]; exact Ideal.mem_map_of_mem _ h
  · rw [Iwasawa.isUnit_iff, RingHom.comp_apply, aug_mapCoeff, aug_comul₀]; exact Bdry.isUnit_T _ _

variable (Λ) in
def comul : E.𝔸 Λ →+* Iwasawa (E.𝔸 Λ) G := (E.exists_comul Λ).choose

theorem comul_algebraMap (a) : E.comul Λ (algebraMap _ _ a) = mapCoeff G (algebraMap _ _) (comul₀ G Λ a) := (E.exists_comul Λ).choose_spec a

theorem aug_comul (x) : aug _ G (E.comul Λ x) = x :=
  DFunLike.congr_fun (Bdry.hom_ext (E.𝕀 Λ) (F := .id _) (F' := (aug _ G).toRingHom.comp (E.comul Λ)) (fun _ h => Ideal.mem_map_of_mem _ h)
    (by simp [comul_algebraMap, aug_mapCoeff, aug_comul₀])).symm x

variable {E} in
theorem comul_map_eq (h : E.IsHom E' φ) (F : E.𝔸 Λ →+* Iwasawa (E'.𝔸 Λ) H) (F₀ : Iwasawa Λ G →+* Iwasawa (Iwasawa Λ H) H)
    (e : ∀ a, F (algebraMap _ _ a) = mapCoeff H (algebraMap _ _) (F₀ a)) (hA : ∀ a, F₀ (algebraMap Λ _ a) = comul₀ H Λ (algebraMap Λ _ a))
    (hG : ∀ g, F₀ (Iwasawa.of Λ g) = comul₀ H Λ (Iwasawa.of Λ (φ g))) (x) : E'.comul Λ (map h (.id Λ) x) = F x := by
  have := iwasawa_hom_ext (pIdeal p Λ H) natCast_mem_pIdeal (F := F₀) (F' := (comul₀ H Λ).comp (push Λ φ).toRingHom)
    (fun g => by simpa using of_sub_one_mem_adicIdeal (Ideal.span {(p : Λ)}) (φ g)) (by simp [hA]) (by simp [hG])
  refine DFunLike.congr_fun (Bdry.hom_ext (adicIdeal H (E'.𝕀 Λ)) (F := (E'.comul Λ).comp (map h (.id Λ))) (fun a ha => ?_)
    (by simp [e, this, comul_algebraMap])) x
  rw [mem_adicIdeal, RingHom.comp_apply, aug_comul]
  exact (extends_map _ h).mem (Ideal.mem_map_of_mem _ ha)

variable {E} in
theorem comul_map (h : E.IsHom E' φ) (x) : E'.comul Λ (map h (.id Λ) x) = mapCoeff H (map h (.id Λ)) (push _ φ (E.comul Λ x)) := by
  refine comul_map_eq h ((mapCoeff H (map h (.id Λ))).comp ((push _ φ).toRingHom.comp (E.comul Λ)))
    ((mapCoeff H (push Λ φ).toRingHom).comp ((push _ φ).toRingHom.comp (comul₀ G Λ))) (fun a => ?_) (by simp) (by simp) x
  simp only [RingHom.comp_apply, comul_algebraMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, push_mapCoeff, mapCoeff_mapCoeff]
  congr 2; exact RingHom.ext (by simp)

theorem isHom_ppow (k : ℕ) : E.IsHom E (.id G ^ p ^ k) :=
  ⟨fun d h => by simpa using pow_mem h _, fun d _ => by simp [hp.out.ne_zero]⟩

theorem subring_eq_top (f : R →+* R) (u : G →* R) {k : ℕ} (hu : ∀ g, f (u g) = u g ^ p ^ k) (I : Ideal R) [IsAdicComplete I R] (hI : I.map f ≤ I)
    (S : Subring R) (h1 : ∀ a, f a ∈ S) (h2 : ∀ g, u g ∈ S)
    (h : ∀ S : Subring R, (∀ a, f a ∈ S) → (∀ g, u g ∈ S) → ∀ x, ∃ y ∈ S, x - y ∈ I.map f) (x) : x ∈ S := by
  suffices ∀ (A : Type) [CommRing A] (_ : Algebra A R) (J : Ideal A) [IsAdicComplete J A], J.map (algebraMap A R) = I.map f →
    (algebraMap A R).range = f.range → x ∈ S from this R f.toAlgebra I rfl rfl
  intro A _ _ J _ eJ er
  have : IsHausdorff J R := .of_map (eJ.trans_le hI)
  have := Subgroup.quotient_finite_of_isOpen _ (IsFiniteZpModule.isOpen_range_pow (G := G) k)
  let s := Set.range fun q : G ⧸ (powMonoidHom (p ^ k) : G →* G).range => u q.out
  have m a : f a ∈ Algebra.adjoin A s := Subalgebra.range_le _ (er.ge ⟨a, rfl⟩)
  have := CA.eq_top_of_complete J (fg_adjoin_of_finite (R := A) (s := s) (Set.finite_range _) (Set.forall_mem_range.2 fun q =>
    .of_pow (NeZero.pos (p ^ k)) (by obtain ⟨a, e⟩ := er.ge ⟨_, hu q.out⟩; exact e ▸ isIntegral_algebraMap))) <| eq_top_iff.2 fun x _ => by
      obtain ⟨y, hy, e⟩ := h (Algebra.adjoin A s).toSubring m (fun g => by
        obtain ⟨⟨_, d, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul (powMonoidHom (p ^ k) : G →* G).range g
        have := mul_mem (Algebra.subset_adjoin (s := s) ⟨g, congrArg u e⟩) (m (u d⁻¹))
        rw [hu, ← map_pow, ← map_mul] at this
        simpa [-map_mul] using this) x
      exact Submodule.mem_sup.2 ⟨y, hy, x - y, by rwa [Ideal.smul_top_eq_map, eJ], add_sub_cancel _ _⟩
  exact Algebra.adjoin_le (S := ⟨S.toSubsemiring, fun a => (er.le ⟨a, rfl⟩).elim fun b e => e ▸ h1 b⟩)
    (Set.range_subset_iff.2 fun _ => h2 _) (this.ge (Submodule.mem_top (x := x)))

theorem iwasawa_mem_subring {k : ℕ} (S : Subring (Iwasawa Λ G)) (h1 : ∀ a, push Λ (.id G ^ p ^ k) a ∈ S) (h2 : ∀ g, Iwasawa.of Λ g ∈ S) (x) : x ∈ S := by
  refine subring_eq_top (k := k) (push Λ (.id G ^ p ^ k)).toRingHom (Iwasawa.of Λ) (by simp) (pIdeal p Λ G)
    (Ideal.map_le_iff_le_comap.2 fun a => by simp [mem_adicIdeal (p := p), aug_push]) S
    (fun a => by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; exact h1 a) h2 (fun S h1 h2 x => ?_) x
  let U : OpenSubgroup G := ⟨_, IsFiniteZpModule.isOpen_range_pow G k⟩
  obtain ⟨y, hy, e⟩ := exists_proj_eq U S (fun a => by simpa using h1 (algebraMap Λ _ a)) h2 (proj U x)
  refine ⟨y, hy, augIdeal_le.2 ?_ ((ker_proj (p := p) U).le (by simp [e]))⟩
  rintro _ ⟨g, rfl⟩
  simpa using Ideal.mem_map_of_mem (push Λ (.id G ^ p ^ k)).toRingHom (of_sub_one_mem_adicIdeal (Ideal.span {(p : Λ)}) g)

theorem mem_subring {k : ℕ} (S : Subring (E.𝔸 Λ)) (h1 : ∀ a, map (E.isHom_ppow k) (.id Λ) a ∈ S) (h2 : ∀ g, (E.univ Λ g).1 ∈ S) (x) : x ∈ S := by
  refine subring_eq_top (k := k) (map (E.isHom_ppow k) (.id Λ)) ((Units.coeHom _).comp (E.univ Λ)) (by simp [coe_univ]) (E.𝕀 Λ)
    (Ideal.map_le_iff_le_comap.2 fun _ h => (extends_map _ _).mem h) S h1 h2 (fun S h1 h2 x => ?_) x
  have m (a : Iwasawa Λ G) : algebraMap _ _ a ∈ S :=
    iwasawa_mem_subring (k := k) (S.comap (algebraMap (Iwasawa Λ G) (E.𝔸 Λ))) (fun a => by simpa using h1 (algebraMap _ _ a)) h2 a
  have mi : Bdry.inv _ _ ∈ S := by
    obtain ⟨c, hc⟩ := sub_one_dvd_pow_sub_one (Iwasawa.of Λ E.γ) (p ^ k)
    have e := Bdry.pow_mul_inv_pow (I := E.I Λ) (T := E.T Λ) 1
    rw [pow_one, pow_one] at e
    have t : map (E.isHom_ppow k) (.id Λ) (algebraMap _ _ (E.T Λ)) = algebraMap _ _ (E.T Λ * c) := by
      rw [map_algebraMap]; exact congrArg _ (by simpa [T] using hc)
    refine Set.mem_of_eq_of_mem ((Bdry.isUnit_T _ _).mul_left_cancel ?_) (mul_mem (m c) (h1 (Bdry.inv _ _)))
    rw [← mul_assoc, ← map_mul, ← t, ← map_mul, e, map_one]
  have hJ a (h : a ∈ E.I Λ) : push Λ (.id G ^ p ^ k) a ∈ ((E.𝕀 Λ).map (map (E.isHom_ppow k) (.id Λ))).comap (algebraMap _ _) := by
    simpa using Ideal.mem_map_of_mem (I := E.𝕀 Λ) (map (E.isHom_ppow k) (.id Λ)) (Ideal.mem_map_of_mem _ h)
  generalize (E.𝕀 Λ).map (map (E.isHom_ppow k) (.id Λ)) = J at hJ
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := E.𝕀 Λ) (J := J) (Ideal.map_le_iff_le_comap.2 <| by
    rw [Ideal.comap_radical]
    refine E.I_le (fun a h => Ideal.le_radical (by simpa using hJ _ (E.algebraMap_mem_I h))) fun d a b => ⟨p ^ k, ?_⟩
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out (Iwasawa.of Λ d - 1) 1 k
    rw [sub_add_cancel] at hr
    exact Set.mem_of_eq_of_mem (by simp [hr]; ring) (sub_mem (hJ _ (E.of_sub_one_mem_I Λ a b))
      (Ideal.mul_mem_right ((Iwasawa.of Λ d - 1) * r) _ (hJ _ (E.natCast_mem_I (Λ := Λ)))))) (Ideal.fg_of_isNoetherianRing _)
  obtain ⟨a, i, h⟩ := Bdry.approx x n
  exact ⟨_, mul_mem (m a) (pow_mem mi i), hn h⟩

variable {E} {f f' f'' : E.𝔸 Λ →+* R}

def Akin (f f' : E.𝔸 Λ →+* R) : Prop := ∃ (k : ℕ) (h : E.IsHom E (.id G ^ p ^ k)), ∀ a, f (map h (.id Λ) a) = f' (map h (.id Λ) a)

theorem map_ppow (h : E.IsHom E' φ) (k : ℕ) (a) :
    map h (.id Λ) (map (E.isHom_ppow k) (.id Λ) a) = map (E'.isHom_ppow k) (.id Λ) (map h (.id Λ) a) :=
  DFunLike.congr_fun (Bdry.hom_ext (E'.𝕀 Λ) (F := (map h (.id Λ)).comp (map (E.isHom_ppow k) (.id Λ)))
    (F' := (map (E'.isHom_ppow k) (.id Λ)).comp (map h (.id Λ)))
    (fun _ m => (extends_map _ h).mem ((extends_map _ _).mem (Ideal.mem_map_of_mem _ m)))
    (by simp [push_push, show φ.comp (.id G ^ p ^ k) = (ContinuousMonoidHom.id H ^ p ^ k).comp φ by ext; simp])) a

theorem Akin.comp {f f' : E'.𝔸 Λ →+* R} (e : Akin f f') (h : E.IsHom E' φ) : Akin (f.comp (map h (.id Λ))) (f'.comp (map h (.id Λ))) :=
  e.imp fun k ⟨_, e⟩ => ⟨E.isHom_ppow k, fun a => by rw [RingHom.comp_apply, RingHom.comp_apply, map_ppow, e]⟩

theorem Akin.trans (h : Akin f f') (h' : Akin f' f'') : Akin f f'' := by
  obtain ⟨k, a, h⟩ := h
  obtain ⟨l, b, h'⟩ := h'
  have c := E.isHom_ppow (l + k)
  refine ⟨l + k, ?_⟩
  rw [show .id G ^ p ^ (l + k) = (ContinuousMonoidHom.id G ^ p ^ k).comp (.id G ^ p ^ l) by ext; simp [pow_add, pow_mul]] at c ⊢
  refine ⟨c, fun x => ?_⟩
  rw [show map c (.id Λ) x = _ from (map_map (.id Λ) b a (.id Λ) c x).symm, h, map_ppow, h']

theorem Akin.coeff (h : Akin f f') (a : Λ) : f (algebraMap Λ _ a) = f' (algebraMap Λ _ a) := by
  obtain ⟨k, i, h⟩ := h; rw [← i.map_coeff, h]

theorem Akin.eq (h : Akin f f'') (h' : Akin f' f'') (e : ∀ g, f (E.univ Λ g) = f' (E.univ Λ g)) : f = f' := by
  obtain ⟨k, _, h⟩ := h.trans (h'.imp fun _ h => h.imp fun _ h a => (h a).symm)
  exact RingHom.ext (E.mem_subring (f.eqLocus f') h e)

theorem exists_akin (f : E.𝔸 Λ →+* R) (ν : G →* R) {k : ℕ} (h : ν ^ p ^ k = 1) : ∃ f', Akin f' f ∧ ∀ g, f' (E.univ Λ g) = f (E.univ Λ g) * ν g := by
  have h g : ν g ^ p ^ k = 1 := DFunLike.congr_fun h g
  have c : AdicCont ⊥ ν.toHomUnits := .of_isOpen_ker _ (Subgroup.isOpen_mono (by rintro _ ⟨g, rfl⟩; ext; simp [h]) (IsFiniteZpModule.isOpen_range_pow G k))
  refine ⟨(eval f ⊥ _ c).comp (E.comul Λ), ⟨k, E.isHom_ppow k, fun a => ?_⟩, by simp [coe_univ, comul_algebraMap]⟩
  have := ringHom_ext (p := p) ⊥ (F := (f.comp (map (E.isHom_ppow k) (.id Λ))).comp (aug _ G).toRingHom)
    (F' := (eval f ⊥ _ c).comp ((mapCoeff G (map (E.isHom_ppow k) (.id Λ))).comp (push _ (.id G ^ p ^ k)).toRingHom))
    (fun n => ⟨⊤, by simp⟩) (by simp) (by simp [h])
  simpa [aug_comul, comul_map] using (DFunLike.congr_fun this (E.comul Λ a)).symm

end ArtinSoluble.L.Edge
