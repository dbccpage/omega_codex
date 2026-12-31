import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Heisenberg
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.CuspLifting

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.TripodMap
open Function SurfaceGroup

variable {g n : ℕ} {G : Type} [Group G]

@[simp] theorem splitLast_a (i : Fin g) : splitLast (n := n) (a i) = a i := lift_a ..

@[simp] theorem splitLast_b (i : Fin g) : splitLast (n := n) (b i) = b i := lift_b ..

@[simp] theorem splitLast_castSucc (i : Fin n) : splitLast (g := g) (c i.castSucc) = c i.castSucc.castSucc := by
  simp [splitLast]

@[simp] theorem splitLast_last :
    splitLast (g := g) (c (.last n)) = c (Fin.last n).castSucc * c (.last (n + 1)) := by simp [splitLast]

@[simp] theorem fill_comp_splitLast : fillLast.comp (splitLast (g := g) (n := n)) = .id _ :=
  hom_ext (by simp) (by simp) (Fin.lastCases (by simp; rfl) fun i => by simp; rfl)

@[simp] theorem fill_splitLast (z : SurfaceGroup g (n + 1)) : fillLast (splitLast z) = z :=
  congr($fill_comp_splitLast z)

@[simp] theorem tripod_x : tripod (g := g) (η (c 0)) = η (c (Fin.last n).castSucc) := word_x ..

@[simp] theorem tripod_y : tripod (g := g) (η (c 1)) = η (c (Fin.last (n + 1))) := word_y ..

def glue (f : SurfaceGroup g (n + 1) →* G) (u v : G) (h : u * v = f (c (.last n))) :
    SurfaceGroup g (n + 2) →* G :=
  lift (f <| a ·) (f <| b ·) (Fin.snoc (Fin.snoc (f <| c ·.castSucc) u) v)
    (by simpa [surfaceWord_succ, map_surfaceWord, mul_assoc, h] using congrArg f relation)

@[simp] theorem glue_x (f : SurfaceGroup g (n + 1) →* G) (u v h) : glue f u v h (c (Fin.last n).castSucc) = u := by
  simp [glue]

@[simp] theorem glue_y (f : SurfaceGroup g (n + 1) →* G) (u v h) : glue f u v h (c (.last (n + 1))) = v := by
  simp [glue]

@[simp] theorem glue_splitLast (f : SurfaceGroup g (n + 1) →* G) (u v h z) : glue f u v h (splitLast z) = f z :=
  congr($(hom_ext (f := (glue f u v h).comp splitLast) (f' := f) (by simp [glue]) (by simp [glue])
    (Fin.lastCases (by simpa) (by simp [glue]))) z)

theorem mem_of_splitLast (S : Subgroup (SurfaceGroup g (n + 2))) (h : ∀ z, splitLast z ∈ S)
    (hy : c (.last (n + 1)) ∈ S) : ∀ z, z ∈ S :=
  mem_of_generators S (fun i => by simpa using h (a i)) (fun i => by simpa using h (b i)) <|
    Fin.lastCases hy <| Fin.lastCases (by simpa using mul_mem (h (c (.last n))) (inv_mem hy))
      fun i => by simpa using h (c i.castSucc)

theorem ext_of_splitLast {f f' : SurfaceGroup g (n + 2) →* G} (h : ∀ z, f (splitLast z) = f' (splitLast z))
    (hy : f (c (.last (n + 1))) = f' (c (.last (n + 1)))) : f = f' :=
  MonoidHom.ext (mem_of_splitLast (f.eqLocus f') h hy)

theorem mem_of_pieces (S : Subgroup (ProSurface g (n + 2))) (hS : IsClosed (S : Set (ProSurface g (n + 2))))
    (h : ∀ z, hat splitLast z ∈ S) (h' : ∀ w, tripod w ∈ S) (z) : z ∈ S :=
  denseRange_η.induction_on (p := (· ∈ S)) z hS <|
    mem_of_splitLast (S.comap η) (fun z => by simpa using h (η z)) (by simpa using h' (η (c 1)))

variable (g n) in
def lastCuspsLoop : ProSurface g (n + 2) := η (c (Fin.last n).castSucc) * η (c (.last (n + 1)))

theorem separatingCurve_eq_splitLast : lastCuspsLoop g n = hat splitLast (η (c (.last n))) := by simp [lastCuspsLoop]

theorem separatingCurve_eq_tripod : lastCuspsLoop g n = tripod (η (c 0) * η (c 1)) := by simp [lastCuspsLoop]

@[simp] theorem fillLast_separatingCurve : hat fillLast (lastCuspsLoop g n) = η (c (.last n)) := by simp [lastCuspsLoop]; rfl

def halfTwist : MulAut (SurfaceGroup g (n + 2)) :=
  letI x : SurfaceGroup g (n + 2) := c (Fin.last n).castSucc
  letI y : SurfaceGroup g (n + 2) := c (.last (n + 1))
  (glue splitLast (x * y * x⁻¹) x (by simp [x, y])).toMulEquiv
    (glue splitLast y (y⁻¹ * x * y) (by simp [x, y, mul_assoc]))
    (ext_of_splitLast (by simp) (by simp [x, y])) (ext_of_splitLast (by simp) (by simp [x, y, mul_assoc]))

@[simp] theorem halfTwist_splitLast (z : SurfaceGroup g (n + 1)) : halfTwist (splitLast z) = splitLast z := by
  simp [halfTwist]

@[simp] theorem halfTwist_castSucc (i : Fin n) :
    halfTwist (g := g) (c i.castSucc.castSucc) = c i.castSucc.castSucc := by
  rw [← splitLast_castSucc, halfTwist_splitLast]

@[simp] theorem halfTwist_x : halfTwist (g := g) (c (Fin.last n).castSucc) =
    c (Fin.last n).castSucc * c (.last (n + 1)) * (c (Fin.last n).castSucc)⁻¹ := by simp [halfTwist]

@[simp] theorem halfTwist_y : halfTwist (g := g) (c (.last (n + 1))) = c (Fin.last n).castSucc := by
  simp [halfTwist]

theorem isConj_halfTwist (i : Fin (n + 2)) :
    IsConj (c (Equiv.swap (Fin.last n).castSucc (.last (n + 1)) i)) (halfTwist (g := g) (c i)) := by
  refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i => ?_) i
  · rw [Equiv.swap_apply_right, halfTwist_y]
  · simp
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), halfTwist_castSucc]

theorem fill_halfTwist_halfTwist (z : SurfaceGroup g (n + 2)) : fillLast (halfTwist (halfTwist z)) = fillLast z := by
  have : fillLast.comp (halfTwist * halfTwist : MulAut (SurfaceGroup g (n + 2))).toMonoidHom = fillLast :=
    ext_of_splitLast (by simp) (by simp)
  simpa using DFunLike.congr_fun this z

theorem zpow_apply [TopologicalSpace G] {t : Aut G} {u z : G} (hu : t u = u) (hz : t z = u * z * u⁻¹) (k : ℤ) :
    (t ^ k) z = u ^ k * z * (u ^ k)⁻¹ := by
  have step (k : ℤ) : (t ^ (k + 1)) z = u ^ (k + 1) * z * (u ^ (k + 1))⁻¹ ↔ (t ^ k) z = u ^ k * z * (u ^ k)⁻¹ := by
    rw [← (EquivLike.injective t).eq_iff (a := (t ^ k) z), zpow_add_one u, add_comm, zpow_one_add]
    simp [hu, hz, mul_assoc]
  induction k with
  | zero => simp
  | succ k h => exact (step k).2 h
  | pred k h => exact (step _).1 (by rwa [sub_add_cancel])

variable (g n) in
def twist : Completion (Multiplicative ℤ) →ₜ* Aut (ProSurface g (n + 2)) := power (hatAut (halfTwist * halfTwist))

theorem twist_mem_pushes (m) : twist g n m ∈ pushes g (n + 1) := by
  suffices h : halfTwist * halfTwist ∈ BraidGroup g ((n + 1).le_add_right 1) from
    Subgroup.topologicalClosure_mono (Subgroup.zpowers_le.2 (Subgroup.mem_map_of_mem hatAut h))
      (mem_closure_zpowers.2 ⟨m, rfl⟩)
  refine ⟨fun i => ?_, 1, fun z => by simpa using fill_halfTwist_halfTwist z⟩
  have := (isConj_halfTwist _).trans (halfTwist.toMonoidHom.map_isConj (isConj_halfTwist (g := g) i))
  rwa [Equiv.swap_apply_self] at this

@[simp] theorem twist_splitLast (m z) : twist g n m (hat splitLast z) = hat splitLast z := by
  refine Completion.ext (f := fun m => twist g n m (hat splitLast z)) (f' := fun _ => _) (fun k => ?_)
    (by fun_prop) continuous_const m
  rw [twist, power_η, zpow_apply (map_one _)]
  · simp
  · revert z
    exact Completion.ext (by simp)

@[simp] theorem twist_separatingCurve (m) : twist g n m (lastCuspsLoop g n) = lastCuspsLoop g n := by rw [separatingCurve_eq_splitLast, twist_splitLast]

theorem twist_tripod (m w) : twist g n m (tripod w) = power (lastCuspsLoop g n) m * tripod w * (power (lastCuspsLoop g n) m)⁻¹ := by
  revert m
  refine Completion.ext fun k => ?_
  rw [twist, power_η, power_η]
  refine zpow_apply (by simp [lastCuspsLoop]) ?_ _
  rw [← innerAut_apply, tripod, map_word, map_word]
  simp [lastCuspsLoop, mul_assoc]

@[simp] theorem fill_twist (m z) : hat fillLast (twist g n m z) = hat fillLast z := by
  revert z
  refine Completion.ext (mem_of_splitLast
    ((((hat fillLast).1.comp (twist g n m).hom.1).eqLocus (hat fillLast).1).comap η) (fun z => ?_) ?_)
  all_goals change hat fillLast (twist g n m (η _)) = hat fillLast (η _)
  · rw [← hat_η splitLast, twist_splitLast]
  · rw [← tripod_y, twist_tripod]
    simp

theorem exists_centraliser (hyp : 0 < 2 * g + n) [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    (q : ProSurface g (n + 2) →ₜ* G) (H : Subgroup G) (hH : q (lastCuspsLoop g n) ∈ H) :
    ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : DiscreteTopology Q)
      (f : ProSurface g (n + 2) →ₜ* Q) (k : ℕ), ∀ z, Commute (f (lastCuspsLoop g n) ^ k) (f z) ↔ q z ∈ H := by
  obtain ⟨E, _, _, π, ι, m, hι, hm, hpow, hcomm⟩ := Push.exists_centraliser H
  obtain ⟨C, _, _, φ, ht, hφ⟩ := Heisenberg.exists_heisenberg_lift π hyp (fun x => ⟨_, hι x⟩) (q.1.comp η)
    (m * ι (q (lastCuspsLoop g n))) (by simp [hm, hι, lastCuspsLoop])
  let _ : TopologicalSpace (E ≀ᵣ C) := ⊥
  have : DiscreteTopology (E ≀ᵣ C) := ⟨rfl⟩
  have hq (s) : ∀ z, π ((Completion.lift φ z).left s) = q z := Completion.ext (by simp [hφ])
    ((continuous_of_discreteTopology (f := fun p : E ≀ᵣ C => π (p.left s))).comp (by fun_prop))
  have hs : Completion.lift φ (lastCuspsLoop g n) ^ Nat.card G = (Push.constant m)⁻¹ := by
    rw [lastCuspsLoop, ← map_mul η, Completion.lift_η, ht, ← map_pow, ((hcomm _).2 (by rwa [hι])).mul_pow, hpow,
      ← map_pow, pow_card_eq_one', map_one, mul_one, map_inv]
  refine ⟨E ≀ᵣ C, inferInstance, _, this, Completion.lift φ, Nat.card G, fun z => ?_⟩
  rw [hs, Commute.inv_left_iff, Commute.symm_iff, ← forall_const C (b := q z ∈ H)]
  exact Heisenberg.semiconjBy_constant.trans <| forall_congr' fun s => hq s z ▸ Commute.symm_iff.trans (hcomm _)

theorem mem_range_of_conj (hyp : 0 < 2 * g + n) [TopologicalSpace G] [CompactSpace G]
    (ι : G →ₜ* ProSurface g (n + 2)) (t : Aut (ProSurface g (n + 2))) (he : lastCuspsLoop g n ∈ Set.range ι)
    (hι : ∀ w, t (ι w) = lastCuspsLoop g n * ι w * (lastCuspsLoop g n)⁻¹)
    (ht : ∀ z ∈ Set.range (hat splitLast) ∪ Set.range tripod, t z = z ∨ z ∈ Set.range ι) {z}
    (hz : t z = lastCuspsLoop g n * z * (lastCuspsLoop g n)⁻¹) : z ∈ Set.range ι := by
  refine mem_of_finite_quotients (isCompact_range (map_continuous ι)).isClosed fun _ _ _ _ _ q _ => ?_
  obtain ⟨Q, _, _, _, f, k, hf⟩ := exists_centraliser hyp q (ι.1.range.map q.1) ⟨_, he, rfl⟩
  have fixed : t (lastCuspsLoop g n) = lastCuspsLoop g n := by obtain ⟨w, hw⟩ := he; simpa [hw] using hι w
  have conj {z} (hz : t z = lastCuspsLoop g n * z * (lastCuspsLoop g n)⁻¹) :
      f ((t ^ (k : ℤ)) z) = f z ↔ q z ∈ q '' Set.range ι := by
    refine .trans ?_ (hf z)
    rw [zpow_apply fixed hz]
    simp [mul_inv_eq_iff_eq_mul, commute_iff_eq]
  have key (z) (hz : z ∈ Set.range (hat splitLast) ∪ Set.range tripod) : f ((t ^ (k : ℤ)) z) = f z := by
    obtain h | ⟨w, rfl⟩ := ht z hz
    · rw [zpow_apply (map_one t) (by simpa)]
      simp
    · exact (conj (hι w)).2 ⟨_, ⟨w, rfl⟩, rfl⟩
  exact (conj hz).1 (mem_of_pieces ((f.comp (t ^ (k : ℤ)).hom).1.eqLocus f.1)
    (isClosed_eq (f.comp _).2 f.2) (fun z => key _ (.inl ⟨z, rfl⟩)) (fun w => key _ (.inr ⟨w, rfl⟩)) z)

theorem mem_range_tripod (hyp : 0 < 2 * g + n) {z}
    (hz : twist g n (η (.ofAdd 1)) z = lastCuspsLoop g n * z * (lastCuspsLoop g n)⁻¹) : z ∈ Set.range tripod :=
  mem_range_of_conj hyp tripod _ ⟨_, separatingCurve_eq_tripod.symm⟩ (by simp [twist_tripod])
    (fun _ => Or.imp_left fun ⟨_, h⟩ => h ▸ twist_splitLast ..) hz

theorem mem_range_splitLast (hyp : 0 < 2 * g + n) {z} (hz : twist g n (η (.ofAdd 1)) z = z) :
    z ∈ Set.range (hat splitLast) := by
  refine mem_range_of_conj hyp _ (inn (lastCuspsLoop g n) * twist g n (η (.ofAdd 1))⁻¹) ⟨_, separatingCurve_eq_splitLast.symm⟩
    (by simp [-map_inv]) (fun _ h => h.symm.imp_left ?_) ?_
  · rintro ⟨w, rfl⟩
    rw [Aut.mul_apply, twist_tripod, innerAut_apply]
    simp [mul_assoc]
  · nth_rw 1 [← hz]
    simp

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.TripodMap
