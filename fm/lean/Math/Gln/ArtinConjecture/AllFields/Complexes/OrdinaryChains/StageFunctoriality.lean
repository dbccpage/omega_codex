import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stages.Norms
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stages.LocalReciprocity
noncomputable section
open scoped Classical
open ArtinSoluble NumberField Function Filter
open ArtinSoluble.C.Zeta (pl grp)
namespace ArtinAllFields.StageFunctoriality
open Cx Cx.Lc Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' F'' : Fld E} (S : F.Lev) (S' : F'.Lev) {S'' : F''.Lev} {s t : ℕ → GQ} {V V' : Set (Place p)}
  {T : ∀ m, Set (Pl (F.StageField m))} {T' : ∀ m, Set (Pl (F'.StageField m))}

theorem under_surj {m} : Surjective (F.under m) := C.Zeta.ArtinReciprocity.place_surjective₂ (F.field m)

def IsSt (V : Set (Place p)) (T : ∀ m, Set (Pl (F.StageField m))) : Prop := ∀ u, Place.ofSeq p u ∈ V ↔ ∀ᶠ m in NatHyperfilter, F.under m (u m) ∈ T m

theorem place_mem (h : IsStable F.G V) {w} : (F.prime w).place ∈ V ↔ w ∈ V := by rw [← F.mover_smul, h.smul_mem_iff (F.mover_mem w)]

theorem isSt_of (h : IsStable F.G V) (k : ∀ v : F.Prime, ∀ᶠ m in NatHyperfilter, v.st m ∈ T m ↔ v.place ∈ V) : IsSt V T := fun u =>
  (eventually_const (f := NatHyperfilter.1)).symm.trans <| eventually_congr <| by
    filter_upwards [k (F.prime (.ofSeq p u)), (prime_ofSeq (F := F) _ u).1 rfl] with m a b
    rw [b, a, place_mem h]

theorem isSt_lev : IsSt S.set S.st := isSt_of S.isLevel.stable fun v => (S.mem_st v).mono fun _ h => h.trans S.mem_primes
theorem isSt_wild (F : Fld E) : IsSt (pPlaces p) fun m => wild p (F.StageField m) := isSt_of (isLevel_pPlaces _).stable fun v => v.st_spec.mono fun _ h => h.1
theorem isSt_side (F : Fld E) : IsSt E.P fun m => (F.side m).P := isSt_of (E.isPrimeSet_P F.le).stable fun v => v.st_spec.mono fun _ h => h.2.1

theorem exists_isSt (h : IsPrimeSet F.G V) : ∃ T : ∀ m, Set (Pl (F.StageField m)), IsSt V T := by
  obtain ⟨n, w, r⟩ := h.exists_reps
  refine ⟨fun m => {v | ∃ i, v = (F.prime (w i)).st m}, fun u => ?_⟩
  simp only [Set.mem_setOf_eq, Ultrafilter.eventually_exists_iff, ← prime_ofSeq, F.prime_eq_iff]
  exact ⟨r.surj _, fun ⟨i, g, a, e⟩ => e ▸ h.stable g a _ (r.mem i)⟩

theorem IsSt.mem (h : IsSt V T) (h' : IsSt V' T') (e : ∀ w, ofSeq p s • w ∈ V' ↔ w ∈ V) : ∀ᶠ m in NatHyperfilter, ∀ u, F'.under m (s m • u) ∈ T' m ↔ F.under m u ∈ T m :=
  Z.los fun u => by
    filter_upwards [ev_iff (h u), ev_iff (h' fun m => s m • u m)] with m a b
    rw [a, b, ← Place.ofSeq_smul, e]

theorem IsSt.below (h : IsSt V T) (h' : IsSt V' T') (e : ∀ w, ofSeq p s • w ∈ V' ↔ w ∈ V) : ∀ᶠ m in NatHyperfilter, ∀ i, Lifts (s m) i → below i ⁻¹' T m = T' m :=
  (h.mem h' e).mono fun m k i l => Set.ext <| under_surj.forall.2 <| (MulAction.surjective (s m)).forall.2 fun u => by rw [Set.mem_preimage, l.below, k]

theorem conj_localArtinSymbol_of_carries (hg) (hS : ∀ w : Place p, ofSeq p s • w ∈ S ↔ w ∈ S') {f : ∀ m, (Af (F'.StageField m))ˣ →* (Af (F.StageField m))ˣ} (hf : ∀ᶠ m in NatHyperfilter, Carries (s m) (f m)) (x) :
    S'.levelConjugationHom S (ofSeq p s) hg (S'.localArtinSymbol x) = S.localArtinSymbol fun m => f m (x m) := by
  rw [← localArtinSymbol_part_stage S, localArtinSymbol_congr S (y := ∏ v ∈ S'.primes, fun m => part {F.under m (s m • v.seq m)} (f m (part {v.st m} (x m)))), localArtinSymbol_eq_prod S', map_prod, map_prod]
  · refine Finset.prod_congr rfl fun v h => (S'.levelConjugationHom_loc S hg ((seq_mem S').2 h) (symbol_mem _ x).2).trans ?_
    rw [S.localArtinSymbol_single, Place.ofSeq_smul, ← map_inv, ← map_mul, ← map_mul]
    exact loc_eq S (hf.mono fun m k => k.sym _ _ _ (sym_symbol _ _)) (.of_forall fun _ => sym_symbol _ _)
  filter_upwards [hf, (isSt_lev S').mem (isSt_lev S) hS, S'.bijOn_st] with m ⟨⟨β, a, b⟩, _⟩ c d
  simp only [Finset.prod_apply, ← b, ← a, part_part, ← map_prod]
  rw [show β ⁻¹' S.st m = S'.st m from Set.ext (under_surj.forall.2 fun u => by rw [Set.mem_preimage, a, c]), ← d.image_eq,
    Finset.prod_congr rfl (g := fun v => part {v.st m} (x m)) fun v _ => by rw [Set.inter_singleton_of_mem (by rfl)],
    ← Finset.prod_image (f := fun v => part {v} (x m)) d.injOn]
  exact congrArg _ (idele_ext fun v => by simp)

structure Into (s : ℕ → GQ) : Prop where
  grp : ∀ a ∈ F'.G, (ofSeq p s)⁻¹ * a * ofSeq p s ∈ F.G
  lev : ∀ w : Place p, ofSeq p s • w ∈ S' ↔ w ∈ S

def limitTorusMap (s : ℕ → GQ) : S.H →ₜ* S'.H := Classical.epsilon fun f => ∀ x, f (S.localArtinSymbol x) = S'.localArtinSymbol fun m => up F F' m (s m) (x m)

def prt (V : Set (Place p)) : S.H →ₜ* S.H := S.part {v | v.1.place ∈ V}

theorem proj_prt_eq_ite (v x) : S.proj v (prt S V x) = if v.1.place ∈ V then S.proj v x else 1 := (S.proj_part ..).trans (if_congr .rfl rfl rfl)

theorem prt_loc_eq_ite (h : IsStable F.G V) (w a) : prt S V (S.loc w a) = if w ∈ V then S.loc w a else 1 := S.ext_proj fun v => by
  rw [proj_prt_eq_ite, apply_ite (S.proj v), map_one]
  by_cases e : v.1 = F.prime w
  · exact if_congr (by rw [e, place_mem h]) rfl rfl
  · simp [show S.proj v (S.loc w a) = 1 from S.proj_incl_of_ne e _]

theorem prt_recH_eq_recH_part (h : IsStable F.G V) (k : IsSt V T) (x) : prt S V (S.localArtinSymbol x) = S.localArtinSymbol fun m => part (T m) (x m) := by
  rw [S.localArtinSymbol_part]
  exact congrArg (S.part · _) (Set.ext fun v => .trans (by rw [← place_mem h (w := .ofSeq p _), prime_seq]; rfl) (k v.1.seq))

theorem eq_one_of_pow {H : Type} [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] {x : H} (h : ∀ j : ℕ, ∃ y, y ^ p ^ j = x) : x = 1 :=
  IsFiniteZpModule.eq_one fun U => let ⟨j, k⟩ := IsFiniteZpModule.exists_pow_mem U; let ⟨y, e⟩ := h j; e ▸ k y

variable {S S'}

theorem into_one (h : F' ≤ F) (e : S'.set = S.set) : Into S S' 1 := ⟨fun a k => by rw [map_one, inv_one, one_mul, mul_one]; exact h k, by simpa using Set.ext_iff.1 e⟩

namespace Into

theorem lifts (h : Into S S' s) : ∀ᶠ m in NatHyperfilter, ∃ i : F.StageField m →+* F'.StageField m, Lifts (s m) i :=
  .mono (Z.los_eventually_forall fun a k => (F.ofSeq_mem (s⁻¹ * a * s)).1 (by simpa using h.grp _ ((F'.ofSeq_mem a).2 k))) fun m => exists_lifts (F := F) (F' := F') (m := m) (s := s m)

theorem comp (k : Into S' S'' t) (h : Into S S' s) : Into S S'' (t * s) :=
  ⟨fun a m => by simpa [mul_assoc] using h.grp _ (k.grp a m), fun w => by rw [map_mul, mul_smul, k.lev, h.lev]⟩

theorem up_part (h : Into S S' s) (a : IsSt V T) (b : IsSt V' T') (e : ∀ w, ofSeq p s • w ∈ V' ↔ w ∈ V) :
    ∀ᶠ m in NatHyperfilter, ∀ x, up F F' m (s m) (part (T m) x) = part (T' m) (up F F' m (s m) x) := by
  filter_upwards [h.lifts, a.below b e] with m ⟨i, l⟩ k x
  rw [l.up, ideleMap_part, k i l]

theorem limitTorusMap_localArtinSymbol (h : Into S S' s) : ∀ x, limitTorusMap S S' s (S.localArtinSymbol x) = S'.localArtinSymbol fun m => up F F' m (s m) (x m) := by
  refine Classical.epsilon_spec (p := fun f : S.H →ₜ* S'.H => ∀ x, f (S.localArtinSymbol x) = S'.localArtinSymbol fun m => up F F' m (s m) (x m))
    ⟨⟨S.localArtinSymbol.liftOfSurjective S.localArtinSymbol_surjective ⟨S'.localArtinSymbol.comp (.piMap fun m => up F F' m (s m)), fun x (e : _ = _) => ?_⟩, IsFiniteZpModule.continuous _⟩,
      fun x => S.localArtinSymbol.liftOfRightInverse_comp_apply ..⟩
  refine eq_one_of_pow fun j => (S'.exists_pow_eq_localArtinSymbol_iff j fun m => up F F' m (s m) (x m)).2 ?_
  filter_upwards [(S.exists_pow_eq_localArtinSymbol_iff j x).1 ⟨1, by simp [e]⟩, h.up_part (isSt_lev S) (isSt_lev S') h.lev] with m ⟨y, a⟩ b
  exact ⟨_, by rw [← b, ← a, map_pow]⟩

theorem limitTorusMap_limitTorusMap (k : Into S' S'' t) (h : Into S S' s) (x) : limitTorusMap S' S'' t (limitTorusMap S S' s x) = limitTorusMap S S'' (t * s) x := by
  obtain ⟨x, rfl⟩ := S.localArtinSymbol_surjective x
  rw [h.limitTorusMap_localArtinSymbol, k.limitTorusMap_localArtinSymbol, (k.comp h).limitTorusMap_localArtinSymbol]
  exact localArtinSymbol_congr _ (by filter_upwards [h.lifts, k.lifts] with m ⟨_, a⟩ ⟨_, b⟩ using b.up_up a _)

theorem limitTorusMap_eq_conj (h : Into S S s) (hg) : limitTorusMap S S s = S.levelConjugationHom S (ofSeq p s) hg := ContinuousMonoidHom.ext <| S.localArtinSymbol_surjective.forall.2 fun x => by
  rw [h.limitTorusMap_localArtinSymbol, conj_localArtinSymbol_of_carries S S hg h.lev (h.lifts.mono fun _ ⟨_, l⟩ => l.carries)]

end Into

theorem map_localArtinSymbol_eq_norm (h : F' ≤ F) (e : S'.set = S.set) (x) : S'.mapH S h (S'.localArtinSymbol x) = S.localArtinSymbol fun m => nm F F' m (x m) := by
  rw [← conj_localArtinSymbol_of_carries S S' (s := 1) (by simpa using (into_one h e).grp) (by simpa using Set.ext_iff.1 e.symm) ((into_one h e).lifts.mono fun _ ⟨_, l⟩ => l.carries_norm)]
  simp only [map_one]; rfl

theorem limH_prt_comm (h : F' ≤ F) (e : S'.set = S.set) (k : IsStable F.G V) (x) : limitTorusMap S S' 1 (prt S V x) = prt S' V (limitTorusMap S S' 1 x) := by
  have r {F : Fld E} (S : F.Lev) : prt S V = prt S (S.set ∩ V) := congrArg S.part (Set.ext fun v => (and_iff_right (S.mem_primes.1 v.2)).symm)
  have k : IsPrimeSet F.G (S.set ∩ V) := ⟨fun g a w b => ⟨S.isLevel.stable g a w b.1, k g a w b.2⟩, S.isLevel.finite.subset (Set.image_mono Set.inter_subset_left)⟩
  obtain ⟨x, rfl⟩ := S.localArtinSymbol_surjective x
  obtain ⟨T, a⟩ := exists_isSt k
  obtain ⟨T', b⟩ := exists_isSt (F := F') (k.mono h)
  have i := into_one h e
  rw [r, r, e, prt_recH_eq_recH_part S k.stable a, i.limitTorusMap_localArtinSymbol, i.limitTorusMap_localArtinSymbol, prt_recH_eq_recH_part S' (k.mono h).stable b]
  exact localArtinSymbol_congr _ ((i.up_part a b (by simp)).mono fun _ k => k _)

end ArtinAllFields.StageFunctoriality
