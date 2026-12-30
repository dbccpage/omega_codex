import Gln.ArtinConjecture.SolubleLayers.Algebra.Cech.CechComplex
noncomputable section
namespace ArtinSoluble.Cech
open Function Cx
variable {R A B A' B' : Type} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']

variable (R A B) in
@[reducible] def twoObj : ℕ → ModuleCat.{0} R
  | 0 => .of R Unit
  | 1 => .of R A
  | 2 => .of R B
  | _ + 3 => .of R Unit

@[reducible] def two (s : A →ₗ[R] B) : Cx R where
  X n := twoObj R A B n
  d | 0 => 0 | 1 => s | _ + 2 => 0
  dd | 0, _ => map_zero s | _ + 1, _ => rfl

variable {s : A →ₗ[R] B} {s' : A' →ₗ[R] B'} {T : Submonoid R}

def twoMap (α : A →ₗ[R] A') (β : B →ₗ[R] B') (h : ∀ x, s' (α x) = β (s x)) : Hom (two s) (two s') where
  f | 0 => 0 | 1 => α | 2 => β | _ + 3 => 0
  comm | 0, _ => (map_zero α).symm | 1, x => h x | _ + 2, _ => rfl

theorem isQuasiIsoAfterInverting_twoMap {α : A →ₗ[R] A'} {β : B →ₗ[R] B'} (h : ∀ x, s' (α x) = β (s x))
    (h₁ : ∀ x, s x = 0 → α x = 0 → ∃ t ∈ T, t • x = 0)
    (h₂ : ∀ a b, s' a = β b → ∃ t ∈ T, ∃ x, α x = t • a ∧ s x = t • b)
    (h₃ : ∀ y, ∃ t ∈ T, ∃ a b, s' a + β b = t • y) : IsQuasiIsoAfterInverting T (twoMap α β h) := by
  refine fun n => ⟨fun c hc => ?_, fun c => ?_⟩
  all_goals obtain ⟨x, hx, rfl⟩ := cls_surj _ c
  · suffices ∃ t ∈ T, t • x ∈ (two s).B n from this.imp fun t h => ⟨h.1, (cls_eq_zero _).2 h.2⟩
    replace hc : (twoMap α β h).f n x ∈ (two s').B n := (cls_eq_zero _).1 hc
    rcases n with _ | _ | _ | n
    · exact ⟨1, one_mem _, rfl⟩
    · obtain ⟨_, e⟩ := hc
      obtain ⟨t, ht, e⟩ := h₁ x hx e.symm
      exact ⟨t, ht, 0, e.symm⟩
    · obtain ⟨a, e⟩ := hc
      obtain ⟨t, ht, y, -, e⟩ := h₂ a x e
      exact ⟨t, ht, y, e⟩
    · exact ⟨1, one_mem _, 0, rfl⟩
  · rcases n with _ | _ | _ | n
    · exact ⟨1, one_mem _, 0, rfl⟩
    · obtain ⟨t, ht, y, e, e'⟩ := h₂ x 0 (hx.trans (map_zero β).symm)
      exact ⟨t, ht, (two s).cls (n := 1) y (e'.trans (smul_zero t)), cls_congr _ e⟩
    · obtain ⟨t, ht, a, b, e⟩ := h₃ x
      exact ⟨t, ht, (two s).cls (n := 2) b rfl, Eq.symm ((cls_eq_cls _).2 ⟨a, eq_sub_of_add_eq e⟩)⟩
    · exact ⟨1, one_mem _, 0, rfl⟩

variable (f : Fin 5 → R) {I J K : Face}

def mon (I : Face) : Submonoid R := .closure (f '' I.set)

theorem mon_mono (h : I ≤ J) : mon f I ≤ mon f J := Submonoid.closure_mono (Set.image_mono h)
theorem mem_mon {i} (h : i ∈ I.set) : f i ∈ mon f I := Submonoid.subset_closure ⟨i, h, rfl⟩
theorem mon_le : mon f I ≤ T ↔ ∀ i ∈ I.set, f i ∈ T := by simp [mon, Set.subset_def]
theorem mon_of (i) : mon f (.of i) = .powers (f i) := by simp [mon, Submonoid.powers_eq_closure]
theorem mon_sup : mon f (I ⊔ J) = mon f I ⊔ mon f J := by simp [mon, Set.image_union, Submonoid.closure_union]
theorem mon_map {S : Type} [CommRing S] (φ : R →+* S) : mon (φ ∘ f) I = (mon f I).map φ := by
  simp [mon, MonoidHom.map_mclosure, Set.image_image]

variable (A) in
def locRes (h : I ≤ J) : LocalizedModule (mon f I) A →ₗ[R] LocalizedModule (mon f J) A :=
  LocalizedModule.liftOfLE _ _ (mon_mono f h)

@[simp] theorem locRes_mk (h : I ≤ J) (x : A) (t) : locRes A f h (.mk x t) = .mk x ⟨t.1, mon_mono f h t.2⟩ := by
  rw [IsLocalizedModule.mk_eq_mk' _ x, IsLocalizedModule.mk_eq_mk' _ x, eq_comm, IsLocalizedModule.mk'_eq_iff,
    Submonoid.mk_smul, ← map_smul, ← Submonoid.smul_def, IsLocalizedModule.mk'_cancel']
  exact (IsLocalizedModule.liftOfLE_apply _ _ (mon_mono f h) _ _ _).symm

theorem locRes_locRes (h : I ≤ J) (h' : J ≤ K) (x) : locRes A f h' (locRes A f h x) = locRes A f (h.trans h') x := by
  induction x using LocalizedModule.induction_on; simp

theorem locRes_locMap (h : I ≤ J) (φ : A →ₗ[R] B) (x) :
    locRes B f h (locMap _ φ x) = locMap _ φ (locRes A f h x) := by
  induction x using LocalizedModule.induction_on; simp

theorem smul_bijective {t} (ht : t ∈ T) : Bijective fun x : LocalizedModule T A => t • x :=
  (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units (S := T) (LocalizedModule.mkLinearMap T A) ⟨t, ht⟩)

theorem bijAt_mk : BijAt T (LocalizedModule.mkLinearMap T A) :=
  ⟨fun _ => mk_eq_zero.1, fun y => by
    obtain ⟨⟨x, t⟩, e⟩ := IsLocalizedModule.surj T (LocalizedModule.mkLinearMap T A) y
    exact ⟨t, t.2, x, e.symm⟩⟩

theorem bijAt_locRes (h : I ≤ J) (hK : J ≤ I ⊔ K) : BijAt (mon f K) (locRes A f h) := by
  have key t (ht : t ∈ mon f J) := Submonoid.mem_sup.1 (mon_sup f ▸ mon_mono f hK ht)
  refine ⟨fun x => ?_, fun x => ?_⟩
  · induction x using LocalizedModule.induction_on with | h x s => ?_
    simp only [locRes_mk, LocalizedModule.smul'_mk, mk_eq_zero]
    rintro ⟨t, ht, e⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := key t ht
    exact ⟨b, hb, a, ha, by rwa [smul_smul]⟩
  · induction x using LocalizedModule.induction_on with | h x s => ?_
    obtain ⟨a, ha, b, hb, e⟩ := key s s.2
    refine ⟨b, hb, .mk x ⟨a, ha⟩, ?_⟩
    rw [locRes_mk, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
    exact ⟨1, by simp [Submonoid.smul_def, ← e, mul_smul]⟩

end ArtinSoluble.Cech
