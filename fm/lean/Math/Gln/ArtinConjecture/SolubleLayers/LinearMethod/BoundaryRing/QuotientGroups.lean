import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Normality
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.EdgeFilters
open Filter IsLocalRing Function
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L.Edge
open Iwasawa
variable {p : ℕ} [hp : Fact p.Prime] {G H Λ R : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H]
  [IsFiniteZpModule p H] [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [CommRing R] (E : Edge p G) {E' : Edge p H} {φ : G →ₜ* H}

instance pComplete : PComplete p (E.𝔸 Λ) :=
  .of_mem (E.𝕀 Λ) (map_natCast (algebraMap (Iwasawa Λ G) (E.𝔸 Λ)) p ▸ Ideal.mem_map_of_mem _ (E.natCast_mem_I (Λ := Λ)))

theorem of_sub_one_mem_I_iff {d : G} : Iwasawa.of Λ d - 1 ∈ E.I Λ ↔ d ∈ E.D ∧ E.ℓ d = 1 := by
  refine ⟨fun h => ?_, fun h => E.of_sub_one_mem_I Λ h.1 h.2⟩
  rw [← red_eq_zero] at h
  have : Iwasawa.of (ResidueField Λ) (d : G ⧸ E.D₀) = 1 := by simpa [red, sub_eq_zero] using! h
  exact (QuotientGroup.eq_one_iff d).1 ((map_eq_one_iff _ (of_injective (p := p))).1 this)

theorem exists_descend {P G M : Type} [Group P] [Group G] [Group M] (a : P →* G) (h : Surjective a) (b : P →* M) (k : ∀ g, a g = 1 → b g = 1) :
    ∃ c : G →* M, ∀ g, c (a g) = b g := ⟨a.liftOfSurjective h ⟨b, k⟩, a.liftOfRightInverse_comp_apply _ _ _⟩

theorem exists_quot (hs : Surjective φ) (k : ∀ g, φ g = 1 → E.ℓ g = 1) :
    ∃ E' : Edge p H, (∀ g, E'.ℓ (φ g) = E.ℓ g) ∧ ∀ h, h ∈ E'.D ↔ ∃ d ∈ E.D, φ d = h := by
  obtain ⟨c, hc⟩ := exists_descend φ.toMonoidHom hs E.ℓ.toMonoidHom k
  exact ⟨.of ⟨c, ((IsFiniteZpModule.isOpenMap φ hs).isQuotientMap φ.continuous hs).continuous_iff.2 (E.ℓ.continuous.congr fun g => (hc g).symm)⟩
    (E.D.map φ.toMonoidHom) (.subgroup _ (φ.continuous.isClosedMap _ E.isClosed_D)) ⟨_, ⟨_, E.γ_mem, rfl⟩, (hc _).trans_ne E.ℓ_γ⟩, hc, fun _ => .rfl⟩

variable {E}

theorem IsHom.map_coe_univ (h : E.IsHom E' φ) (g) : map h (.id Λ) (E.univ Λ g) = E'.univ Λ (φ g) := by simp [coe_univ]
theorem IsHom.map_coeff (h : E.IsHom E' φ) (a : Λ) : map h (.id Λ) (algebraMap Λ _ a) = algebraMap Λ _ a := by
  rw [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G), map_algebraMap, IsScalarTower.algebraMap_apply Λ (Iwasawa Λ H) (E'.𝔸 Λ)]; simp

variable (Λ)

theorem IsHom.surjective_ker (h : E.IsHom E' φ) (hs : Surjective φ) (hD : ∀ x ∈ E'.D, ∃ n : ℕ, ∃ d ∈ E.D, φ d = x ^ p ^ n) :
    Surjective (map h (.id Λ)) ∧ RingHom.ker (map h (.id Λ)) = (augIdeal Λ {g | φ g = 1}).map (algebraMap (Iwasawa Λ G) _) := by
  have hk : RingHom.ker (push Λ φ).toRingHom = augIdeal Λ {g | φ g = 1} := ker_push (p := p) φ
  have ps : Surjective (push Λ φ).toRingHom := push_surjective (p := p) hs
  rw [← hk]
  have le : (RingHom.ker (push Λ φ).toRingHom).map (algebraMap _ _) ≤ RingHom.ker (map h (.id Λ)) :=
    Ideal.map_le_iff_le_comap.2 fun a (ha : push Λ φ a = 0) => by simp [ha]
  obtain ⟨B, _, _, q, F, qs, qk, hF, _⟩ : ∃ (B : Type) (_ : CommRing B) (_ : IsNoetherianRing B) (q : E.𝔸 Λ →+* B) (F : B →+* E'.𝔸 Λ), Surjective q ∧
      RingHom.ker q = (RingHom.ker (push Λ φ).toRingHom).map (algebraMap _ _) ∧ (∀ x, F (q x) = map h (.id Λ) x) ∧ IsAdicComplete ((E.𝕀 Λ).map q) B :=
    ⟨_, _, inferInstance, Ideal.Quotient.mk _, Ideal.Quotient.lift _ _ le, Ideal.Quotient.mk_surjective, Ideal.mk_ker, fun _ => rfl,
      (IsAdicComplete.map_algebraMap_iff _ _).2 (CA.isAdicComplete_of_finite _)⟩
  obtain ⟨J, _, rad, hJ⟩ : ∃ J : Ideal B, IsAdicComplete J B ∧ J.IsRadical ∧ ∀ a ∈ E.I Λ, q (algebraMap _ _ a) ∈ J :=
    ⟨((E.𝕀 Λ).map q).radical, Adic.isAdicComplete_of_le_radical le_rfl (Ideal.fg_of_isNoetherianRing _), Ideal.radical_isRadical _,
      fun a h => Ideal.le_radical (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ h))⟩
  obtain ⟨f, hf⟩ : ∃ f : Iwasawa Λ H →+* B, ∀ a, f (push Λ φ a) = q (algebraMap _ _ a) :=
    ⟨RingHom.liftOfSurjective _ ps ⟨q.comp (algebraMap _ _), fun a h => qk.ge (Ideal.mem_map_of_mem _ h)⟩, RingHom.liftOfSurjective_comp_apply _ ps _⟩
  have key x (hx : x ∈ E'.D) : ∃ n : ℕ, ∃ d ∈ E.D, (E.ℓ d = 1 ↔ E'.ℓ x = 1) ∧
      q (algebraMap _ _ (Iwasawa.of Λ d - 1)) - f (Iwasawa.of Λ x - 1) ^ p ^ n ∈ J := by
    obtain ⟨n, d, hd, e⟩ := hD x hx
    refine ⟨n, d, hd, by rw [← h.ker d hd, e, map_pow, pow_eq_one_iff_left (NeZero.ne _)], ?_⟩
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out (f (Iwasawa.of Λ x) - 1) 1 n
    refine J.mem_of_dvd ⟨(f (Iwasawa.of Λ x) - 1) * r, ?_⟩ (hJ _ (E.natCast_mem_I (Λ := Λ)))
    rw [sub_add_cancel] at hr
    rw [← hf]; simp only [map_sub, push_of, e, map_pow, hr, map_one, map_natCast]; ring
  obtain ⟨L, hL⟩ := Bdry.exists_lift (I := E'.I Λ) (T := E'.T Λ) J f (Ideal.map_le_iff_le_comap.2 <| E'.I_le
    (fun a ha => by simpa [← hf] using hJ _ (E.algebraMap_mem_I ha)) fun x hx e => by
      obtain ⟨n, d, hd, i, k⟩ := key x hx
      exact rad ⟨_, (J.sub_mem_iff_right (hJ _ (E.of_sub_one_mem_I Λ hd (i.2 e)))).1 k⟩) (by
      obtain ⟨n, d, hd, i, k⟩ := key _ E'.γ_mem
      have := isLocalHom_of_le_jacobson_bot J (IsAdicComplete.le_jacobson_bot J)
      refine (isUnit_pow_iff (NeZero.ne (p ^ n))).1 (.of_map (Ideal.Quotient.mk J) _ ?_)
      rw [T, ← Ideal.Quotient.eq.2 k]
      exact ((E.isUnit_of_sub_mem hd (mt i.1 E'.ℓ_γ) (by simp)).map q).map _)
  have h1 := Bdry.hom_ext J (F := q) (F' := L.comp (map h (.id Λ))) hJ (by simp [hL, hf])
  have h2 := Bdry.hom_ext (E'.𝕀 Λ) (F := .id _) (F' := F.comp L) (fun _ h => Ideal.mem_map_of_mem _ h) (ps.forall.2 (by simp [hL, hf, hF]))
  exact ⟨fun y => (qs (L y)).imp fun x e => by rw [← hF, e]; exact (DFunLike.congr_fun h2 y).symm,
    le.antisymm' fun x hx => qk.le (by simp [h1, RingHom.mem_ker.1 hx])⟩

variable (E) in
theorem exists_line (hD : ∀ g, ∃ n : ℕ, g ^ p ^ n ∈ E.D) : ∃ (Z : Type) (_ : CommGroup Z) (_ : TopologicalSpace Z) (_ : IsFiniteZpModule p Z)
    (EZ : Edge p Z) (r : G →ₜ* Z) (h : E.IsHom EZ r), Surjective r ∧ EZ.D = ⊤ ∧ Injective EZ.ℓ ∧ (∀ g, EZ.ℓ (r g) = E.ℓ g) ∧
      RingHom.ker (map h (.id Λ)) = (augIdeal Λ {g | E.ℓ g = 1}).map (algebraMap (Iwasawa Λ G) _) := by
  let r : G →ₜ* G ⧸ E.top.D₀ := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  have rs : Surjective r := QuotientGroup.mk_surjective
  have k g : r g = 1 ↔ E.ℓ g = 1 := (QuotientGroup.eq_one_iff g).trans (and_iff_right trivial)
  obtain ⟨EZ, e, -⟩ := E.exists_quot rs fun g => (k g).1
  have h : E.IsHom EZ.top r := ⟨fun _ _ => trivial, fun g _ => by rw [← e]; rfl⟩
  refine ⟨_, _, _, inferInstance, EZ.top, r, h, rs, rfl, (injective_iff_map_eq_one _).2 (rs.forall.2 fun g h => (k g).2 (e g ▸ h)), e, ?_⟩
  simpa only [k] using (h.surjective_ker Λ rs (rs.forall.2 fun g _ => (hD g).imp fun n h => ⟨_, h, map_pow r _ _⟩)).2

variable (E) in
theorem exists_isCompleteNoetherianLocal (hD : ∀ g, ∃ n : ℕ, g ^ p ^ n ∈ E.D) :
    ∃ _ : CA.IsCNL (E.𝔸 Λ), (maximalIdeal (E.𝔸 Λ)).comap (algebraMap (Iwasawa Λ G) _) = E.top.I Λ := by
  obtain ⟨s, k⟩ := E.isHom_top.surjective_ker Λ surjective_id fun g _ => (hD g).imp fun n h => ⟨_, h, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : E.𝔸 Λ ≃+* E.top.𝔸 Λ, ∀ x, e x = map E.isHom_top (.id Λ) x :=
    ⟨.ofBijective _ ⟨(RingHom.injective_iff_ker_eq_bot _).2 (k.trans (by simp [augIdeal])), s⟩, fun _ => rfl⟩
  have := E.top.isLocalRing (Λ := Λ) rfl
  have := e.symm.isLocalRing
  have m : maximalIdeal (E.𝔸 Λ) = (E.top.𝕀 Λ).comap e := by
    ext x; rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff e, E.top.isUnit_iff rfl, not_not]; rfl
  have : IsAdicComplete (maximalIdeal (E.𝔸 Λ)) (E.𝔸 Λ) := by
    rw [m, ← Ideal.map_symm, IsAdicComplete.congr_ringEquiv]; infer_instance
  exact ⟨{}, by ext a; simp [m, he, Bdry.algebraMap_mem_ideal]⟩

end ArtinSoluble.L.Edge
