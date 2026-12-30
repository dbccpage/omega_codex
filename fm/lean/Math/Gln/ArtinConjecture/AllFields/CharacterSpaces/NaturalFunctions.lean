import Gln.ArtinConjecture.AllFields.CharacterSpaces.AdicCompletion
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
noncomputable section
namespace ArtinAllFields.AdicCompletionLimits
open ArtinSoluble Iwasawa IsLocalRing
variable {p : ℕ} {O B C R R' Γ Δ : Type} [CommRing O] [CommRing B] [CommRing C] [CommRing R] [CommRing R']
  [CommGroup Γ] [TopologicalSpace Γ] [CommGroup Δ] [TopologicalSpace Δ] {I : Ideal (Iwasawa O Γ)} {M : Submonoid (Iwasawa O Γ)}

theorem map_pull (I : Ideal (Iwasawa O Γ)) (y : Pt O Δ R) (φ : Γ →ₜ* Δ) : (I.map (push O φ).toRingHom).map y = I.map (y.pull φ) := Ideal.map_map _ _

theorem over_map_push_iff {y : Pt O Δ R} {φ : Γ →ₜ* Δ} : Ov (I.map (push O φ).toRingHom) (M.map (push O φ).toRingHom) y ↔ Ov I M (y.pull φ) :=
  ⟨fun h => ⟨map_pull I y φ ▸ h.1, fun a ha => h.2 _ ⟨a, ha, rfl⟩⟩, fun h => ⟨(map_pull I y φ).symm ▸ h.1, by rintro _ ⟨a, ha, rfl⟩; exact h.2 a ha⟩⟩

variable (I M) in
abbrev IsPair (v : Pt O (Γ × Δ) C) : Prop := IsLocalisedAdicCompletion (I.map (push O (.inl Γ Δ)).toRingHom) (M.map (push O (.inl Γ Δ)).toRingHom) v

variable (I M) in
def IsNat (f : ∀ (R : Type) [CommRing R], Pt O (Γ × Δ) R → R) : Prop :=
  ∀ ⦃R R' : Type⦄ [CommRing R] [CommRing R'] (y : Pt O (Γ × Δ) R) (g : R →+* R'), Ov I M y.fst → Ov I M (y.map g).fst → f R' (y.map g) = g (f R y)

theorem exists_isNat {v : Pt O (Γ × Δ) C} (h : IsPair I M v) (c : C) : ∃ f, IsNat I M f ∧ f C v = c := by
  have ex (R : Type) [CommRing R] (y : Pt O (Γ × Δ) R) : ∃ r, ∀ g : C →+* R, Ov I M y.fst → y = g.comp v → r = g c := by
    by_cases o : Ov I M y.fst
    · obtain ⟨g, rfl⟩ := h.lift (over_map_push_iff.2 o)
      exact ⟨g c, fun g' _ e => by rw [h.ext (over_map_push_iff.2 o).1 e]⟩
    · exact ⟨0, fun _ n => (o n).elim⟩
  choose f hf using ex
  refine ⟨f, fun R R' _ _ y g o o' => ?_, hf C v (.id C) (over_map_push_iff.1 h.toOv) rfl⟩
  obtain ⟨k, rfl⟩ := h.lift (over_map_push_iff.2 o)
  rw [hf _ _ k o rfl, hf _ _ (g.comp k) o' rfl]; rfl

variable (I M) in
structure IsNilpotentOnAndInverts (x : Pt O Γ R) : Prop where
  nil : ∃ k : ℕ, I ^ k ≤ RingHom.ker x
  isUnit : ∀ a ∈ M, IsUnit (x a)

theorem IsNilpotentOnAndInverts.isCompleteAndInverts₂ {x : Pt O Γ R} (h : IsNilpotentOnAndInverts I M x) : Ov I M x :=
  ⟨complete_of_nilpotent (h.nil.imp fun k hk => by rw [← Ideal.map_pow]; exact (Ideal.map_eq_bot_iff_le_ker x).2 hk), h.2⟩

theorem Ov.art [IsLocalRing B] [IsLocalRing R] [IsArtinianRing R] {x : Pt O Γ B} (h : Ov I M x) (q : B →+* R) [IsLocalHom q] : Ov I M (x.map q) :=
  ⟨CA.isAdicComplete_of_le (I := maximalIdeal R) (Ideal.map_le_iff_le_comap.2 fun _ ha => map_nonunit q _
    ((jacobson_eq_maximalIdeal _ bot_ne_top).le (h.le_jacobson (Ideal.mem_map_of_mem x ha)))) (IsNoetherian.noetherian _), fun a ha => (h.2 a ha).map q⟩

variable (I M) in
structure IsValues (V : ∀ (R : Type) [CommRing R], Pt O (Γ × Δ) R → R → Prop) : Prop where
  nonempty : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (y : Pt O (Γ × Δ) R), IsNilpotentOnAndInverts I M y.fst → ∃ r, V R y r
  map : ∀ (R R' : Type) [CommRing R] [IsNoetherianRing R] [CommRing R'] [IsNoetherianRing R'] (y : Pt O (Γ × Δ) R) (g : R →+* R'),
    IsNilpotentOnAndInverts I M y.fst → ∀ r, V R y r → V R' (y.map g) (g r)
  lift : ∀ (R R' : Type) [CommRing R] [IsNoetherianRing R] [CommRing R'] [IsNoetherianRing R'] (y : Pt O (Γ × Δ) R) (g : R →+* R'),
    IsNilpotentOnAndInverts I M y.fst → Function.Surjective g → ∀ r', V R' (y.map g) r' → ∃ r, V R y r ∧ g r = r'

variable [Fact p.Prime] [IsFiniteZpModule p Δ]
include p

omit [Fact p.Prime] in
theorem complete_iwasawa {J : Ideal R} (fg : J.FG) (h : IsAdicComplete J R) : IsAdicComplete (J.map (algebraMap R (Iwasawa R Δ))) (Iwasawa R Δ) := by
  have m (n : ℕ) (μ : Iwasawa R Δ) : μ ∈ J.map (algebraMap R _) ^ n ↔ mapCoeff Δ (Ideal.Quotient.mk (J ^ n)) μ = 0 := by
    rw [← RingHom.mem_ker, ker_mapCoeff _ (by rw [Ideal.mk_ker]; exact Submodule.FG.pow fg n), Ideal.mk_ker, Ideal.map_pow]
  refine Adic.isAdicComplete_of (fun μ hμ => eq_zero_of_forall_mapCoeff (fun n : ℕ => Ideal.Quotient.mk (J ^ n))
    (fun a ha => Adic.eq_zero J fun n => Ideal.Quotient.eq_zero_iff_mem.1 (ha n)) fun n => (m n μ).1 (hμ n)) fun f hf => ?_
  simp only [m, map_sub, sub_eq_zero] at hf ⊢
  have ex (U : OpenSubgroup Δ) : ∃ L : Level R U, ∀ n, MonoidAlgebra.mapRingHom _ (Ideal.Quotient.mk (J ^ n)) L = proj U (mapCoeff Δ (Ideal.Quotient.mk _) (f n)) := by
    choose L hL using fun g => Adic.exists_lim J (fun n => (proj U (f n)).coeff g) fun a b le =>
      Ideal.Quotient.eq.1 (by simpa using congrArg (fun μ => (proj U μ).coeff g) (hf a b le))
    exact ⟨.ofCoeff (Finsupp.equivFunOnFinite.symm L), fun n => by ext g; simpa using (Ideal.Quotient.eq.2 (hL g n)).symm⟩
  choose L hL using ex
  refine ⟨.mk L fun U V le => ?_, fun n => Iwasawa.ext fun U => (hL U n).symm⟩
  ext g
  refine eq_of_forall_mk_eq J fun n => ?_
  have c (z : Level R U) : MonoidAlgebra.mapRingHom _ (Ideal.Quotient.mk (J ^ n)) (transition R le z) =
      transition _ le (MonoidAlgebra.mapRingHom _ (Ideal.Quotient.mk (J ^ n)) z) := by
    induction z using Level.induction with
    | single => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  replace c := c (L U)
  rw [hL, transition_proj, ← hL] at c
  simpa using congrArg (·.coeff g) c

variable [PComplete p O] [IsNoetherianRing O] [IsFiniteZpModule p Γ]

variable (Δ) in
theorem Ov.iwasawa {x : Pt O Γ R} (h : Ov I M x) : Ov I M (x.map (algebraMap R (Iwasawa R Δ))) :=
  ⟨by rw [Pt.map, ← Ideal.map_map]; exact complete_iwasawa (.map (IsNoetherian.noetherian I) x) h.1, fun a ha => (h.2 a ha).map (algebraMap R _)⟩

theorem IsValues.exists_isNat {V} (H : IsValues (Δ := Δ) I M V) : ∃ f, IsNat I M f ∧
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (y : Pt O (Γ × Δ) R), IsNilpotentOnAndInverts I M y.fst → V R y (f R y) := by
  obtain ⟨C, _, v, h⟩ : ∃ (C : Type) (_ : CommRing C) (v : Pt O (Γ × Δ) C), IsPair I M v := exists_isLocalisedAdicCompletion _ _
  have o := over_map_push_iff.1 h.toOv
  have := h.noetherian
  set J := I.map v.fst with hJ
  have : IsAdicComplete J C := o.1
  have nil (k : ℕ) : IsNilpotentOnAndInverts I M (v.map (Ideal.Quotient.mk (J ^ k))).fst :=
    ⟨⟨k, fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 ((Ideal.map_pow v.fst I k).le (Ideal.mem_map_of_mem v.fst ha))⟩,
      fun a ha => (o.2 a ha).map (Ideal.Quotient.mk _)⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective.exists.1 (H.nonempty _ _ (nil 0))
  obtain ⟨c, hc⟩ := exists_lim_of_step J (fun k b => V _ (v.map (Ideal.Quotient.mk (J ^ k))) (Ideal.Quotient.mk _ b)) ha fun k b hb => by
    obtain ⟨c, h1, h2⟩ := Ideal.Quotient.mk_surjective.exists.1
      (H.lift _ _ _ (Ideal.Quotient.factor (Ideal.pow_le_pow_right k.le_succ)) (nil (k + 1)) (Ideal.Quotient.factor_surjective _) _ hb)
    exact ⟨c, h1, Ideal.Quotient.eq.1 h2⟩
  obtain ⟨f, hf, rfl⟩ := AdicCompletionLimits.exists_isNat h c
  refine ⟨f, hf, fun R _ _ y hy => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, y = v.map g := h.lift (over_map_push_iff.2 hy.isCompleteAndInverts₂)
  obtain ⟨k, hk⟩ := hy.nil
  obtain ⟨b, hb, e⟩ := hc k
  have le : J ^ k ≤ RingHom.ker g := by rw [hJ, ← Ideal.map_pow]; exact Ideal.map_le_iff_le_comap.2 hk
  rw [Ideal.Quotient.eq.2 e] at hb
  rw [hf v g o hy.isCompleteAndInverts₂]
  exact H.map _ _ _ (Ideal.Quotient.lift _ g le) (nil k) _ hb

theorem IsNat.mem_of_germ {f} (hf : IsNat (Δ := Δ) I M f) [IsLocalRing B] {u : Pt O Γ B} (hu : IsLocalisedAdicCompletion I M u) {J : Ideal B}
    (H : ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : B →+* C) [IsLocalHom q], J ≤ RingHom.ker q → f _ ((u.map q).germ Δ) = 0)
    {y : Pt O (Γ × Δ) R} (hy : Ov I M y.fst) {g : B →+* R} (e : y.fst = u.map g) : f R y ∈ J.map g := by
  obtain ⟨C, _, v, h⟩ : ∃ (C : Type) (_ : CommRing C) (v : Pt O (Γ × Δ) C), IsPair I M v := exists_isLocalisedAdicCompletion _ _
  have o := over_map_push_iff.1 h.toOv
  have := h.noetherian
  have := hu.noetherian
  obtain ⟨k, rfl⟩ : ∃ g, y = v.map g := h.lift (over_map_push_iff.2 hy)
  obtain ⟨j, hj⟩ := hu.lift o
  obtain rfl : g = k.comp j := hu.ext (e ▸ hy).1 (e.symm.trans (congrArg k.comp hj))
  rw [hf v k o hy, ← Ideal.map_map]
  refine Ideal.mem_map_of_mem k (mem_of_forall o.le_jacobson fun n => ?_)
  obtain ⟨c, hc, a, m⟩ := h.dense (f C v) n
  rw [map_pull] at m
  replace m := Ideal.mem_sup_right (S := J.map j) m
  rw [hj, ← Ideal.map_map, ← Ideal.map_pow, ← Ideal.map_sup] at m ⊢
  have le : J ≤ J ⊔ I.map u ^ n := le_sup_left
  generalize J ⊔ I.map u ^ n = K at m le ⊢
  suffices v a ∈ K.map j from (Ideal.unit_mul_mem_iff_mem _ (h.isUnit c hc)).1 (by simpa using add_mem m this)
  have z : prodEquiv O Γ Δ a ∈ RingHom.ker (mapCoeff Δ ((Ideal.Quotient.mk K).comp u)) := Iwasawa.ext fun U => by
    ext t
    suffices u ((proj U (prodEquiv O Γ Δ a)).coeff t) ∈ K by simpa [Ideal.Quotient.eq_zero_iff_mem]
    refine mem_of_forall_artinian_map_eq_zero₂ fun A _ _ _ q _ hq => ?_
    have o1 := (hu.toOv.art q).iwasawa Δ
    have o2 : Ov I M ((u.map q).germ Δ).fst := by rwa [Pt.germ_fst]
    obtain ⟨r, hr⟩ : ∃ g, (u.map q).germ Δ = v.map g := h.lift (over_map_push_iff.2 o2)
    have e1 : (algebraMap A (Iwasawa A Δ)).comp q = r.comp j :=
      hu.ext o1.1 ((Pt.germ_fst (u.map q)).symm.trans ((congrArg Pt.fst hr).trans (congrArg r.comp hj)))
    have e2 : r (f C v) = 0 := by rw [← hf v r o (hr ▸ o2), ← hr, H A q (le.trans hq)]
    have e3 := Ideal.mem_map_of_mem r m
    rw [Ideal.map_map, ← e1, ← Ideal.map_map, (Ideal.map_eq_bot_iff_le_ker q).2 hq, Ideal.map_bot, Ideal.mem_bot, map_sub, map_mul, e2,
      mul_zero, zero_sub, neg_eq_zero, ← Pt.map_apply, ← hr] at e3
    simpa [Pt.germ, Pt.map] using congrArg (fun μ => (proj U μ).coeff t) e3
  rw [ker_mapCoeff _ (IsNoetherian.noetherian _)] at z
  have := (Ideal.map_le_iff_le_comap (K := ((K.map j).comap v).comap (prodEquiv O Γ Δ).symm)).2 (fun b hb => by
    rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, ← prodEquiv_push_inl, AlgEquiv.symm_apply_apply, ← Pt.pull_apply, hj]
    exact Ideal.mem_map_of_mem j (Ideal.Quotient.eq_zero_iff_mem.1 hb)) z
  rwa [Ideal.mem_comap, AlgEquiv.symm_apply_apply] at this

end ArtinAllFields.AdicCompletionLimits
