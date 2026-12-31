import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Cusps
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.TripodMap.Twists
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.PointPushing.Injectivity

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Stability
open Function SurfaceGroup

open Push (Letter gen block proPush)

variable {g n : ℕ} {P : Type} [Group P]

def cusp : ProSurface g (n + 1) := η Push.τ

def incl : ProSurface g (n + 1) →ₜ* ProSurface g (n + 1 + 1) := hat splitLast

def proj : ProSurface g (n + 1 + 1) →ₜ* ProSurface g (n + 1) := hat fillLast

@[simp] theorem proj_incl (z : ProSurface g (n + 1)) : proj (incl z) = z := by simp [proj, incl]

@[simp] theorem proj_cusp : proj (cusp (g := g) (n := n + 1)) = 1 := by simp [proj, cusp]

theorem mem_cusp {z : ProSurface g (n + 1)} : z ∈ inertia g (.last n) ↔ ∃ m, power cusp m = z := mem_inertia

theorem cusp_mem : cusp ∈ inertia g (.last n) := mem_cusp.2 ⟨η (.ofAdd 1), by simp⟩

def loop : Letter g n → ProSurface g (n + 1)
  | .inr (.inl i) => (η (gen (.inr (.inl i))))⁻¹
  | x => η (gen x)

def rim (i : Fin 3) (u t : P) : P := ![u, u * t, t * u] i

@[simp] theorem map_rim {Q F : Type} [Group Q] [FunLike F P Q] [MonoidHomClass F P Q] (f : F) (i u t) :
    f (rim i u t) = rim i (f u) (f t) := by fin_cases i <;> simp [rim]

@[simp] theorem stability_lemma4 (i) (u : P) : rim i u 1 = u := by fin_cases i <;> simp [rim]

def leaving (x y : Letter g n) : Fin 3 :=
  if block y < block x then 1 else if block x < block y then 2 else if y.isLeft ∧ x.isRight then 1 else 0

def entering (x y : Letter g n) : Fin 3 :=
  if block y < block x then 1 else if block x < block y then 2 else if x.isLeft ∧ y.isRight then 2 else 0

@[simp] theorem leaving_self (x : Letter g n) : leaving x x = 0 := by cases x <;> simp [leaving]

@[simp] theorem entering_self (x : Letter g n) : entering x x = 0 := by cases x <;> simp [entering]

@[simp] theorem proPush_cusp (w : ProSurface g (n + 1)) : proPush w cusp = cusp := Push.proPush_apply_τ w

@[simp] theorem proj_proPush (w z : ProSurface g (n + 1 + 1)) : proj (proPush w z) = proj w * proj z * (proj w)⁻¹ :=
  Push.fill_proPush w z

theorem proPush_loop (x y : Letter g n) : proPush (loop x) (loop y) =
    rim (leaving x y) (loop x) cusp * loop y * (rim (entering x y) (loop x) cusp)⁻¹ := by
  have inv (f : MulAut (SurfaceGroup g (n + 1))) (z) : (hatAut f)⁻¹ (η z) = η (f.symm z) := by
    rw [← map_inv, hatAut_η]; rfl
  rcases eq_or_ne (block y) (block x) with h | h
  · rcases x with i | i | i <;>
      first | obtain rfl | rfl := Push.block_eq_handle.1 h | obtain rfl := Push.block_eq_cusp.1 h
    all_goals simp [loop, leaving, entering, rim, cusp, inv, Push.push_gen, Push.push_symm_gen, Push.left,
      Push.right, mul_assoc]
  · have h₁ := Push.push_gen x y
    have h₂ := Push.push_symm_gen x y
    rcases h.lt_or_gt with l | l <;>
      simp only [leaving, entering, Push.left, Push.right, l, l.not_gt, h.symm, ↓reduceIte] at h₁ h₂ ⊢ <;>
      rcases x with i | i | i <;> rcases y with j | j | j <;> simp [loop, rim, cusp, inv, h₁, h₂, mul_assoc]

@[simp] theorem proPush_self (x : Letter g n) : proPush (loop x) (loop x) = loop x := by simp [proPush_loop, rim]

theorem proPush_earlier {x y : Letter g n} (h : block y < block x) :
    proPush (loop x) (loop y) = loop x * cusp * loop y * (loop x * cusp)⁻¹ := by
  simp [proPush_loop, rim, leaving, entering, h]

theorem stability_lemma3 {x y : Letter g n} (h : block x < block y) :
    proPush (loop x) (loop y) = cusp * loop x * loop y * (cusp * loop x)⁻¹ := by
  simp [proPush_loop, rim, leaving, entering, h, h.not_gt]

def old : Letter g n → Letter g (n + 1) := Sum.map id (Sum.map id Fin.castSucc)

theorem incl_loop (x : Letter g n) : incl (loop x) = loop (old x) := by
  rcases x with i | i | i <;> simp [incl, loop, old, gen]

theorem proPush_incl_loop (x y : Letter g n) : proPush (incl (loop x)) (incl (loop y)) =
    rim (leaving x y) (incl (loop x)) cusp * incl (loop y) * (rim (entering x y) (incl (loop x)) cusp)⁻¹ := by
  simp only [incl_loop, proPush_loop]
  rw [show leaving (old x) (old y) = leaving x y by rcases x with i | i | i <;> rcases y with j | j | j <;> rfl,
    show entering (old x) (old y) = entering x y by rcases x with i | i | i <;> rcases y with j | j | j <;> rfl]

theorem incl_cusp : incl (cusp (g := g) (n := n)) = η (c (Fin.last n).castSucc) * cusp := by
  simp [incl, cusp, Push.τ]

theorem proPush_incl_cusp (x : Letter g n) : proPush (incl (loop x)) (η (c (Fin.last n).castSucc)) =
    cusp * incl (loop x) * η (c (Fin.last n).castSucc) * (cusp * incl (loop x))⁻¹ := by
  rw [incl_loop]
  exact stability_lemma3 (y := .inr (.inr (.last n))) (lt_of_eq_of_lt (by rcases x with i | i | i <;> rfl) (Push.block_lt x))

theorem mem_of_loop (S : Subgroup (ProSurface g (n + 1))) (hS : IsClosed (S : Set (ProSurface g (n + 1))))
    (h : ∀ x, loop x ∈ S) (z) : z ∈ S :=
  denseRange_η.induction_on (p := (· ∈ S)) z hS <| Push.mem_of_gen (S.comap η) fun x => by
    have := h x
    rcases x with i | i | i <;> simpa [loop] using this

theorem mem_of_incl (S : Subgroup (ProSurface g (n + 1 + 1))) (hS : IsClosed (S : Set (ProSurface g (n + 1 + 1))))
    (h : ∀ x, incl (loop x) ∈ S) (h' : cusp ∈ S) (z) : z ∈ S :=
  denseRange_η.induction_on (p := (· ∈ S)) z hS <| TripodMap.mem_of_splitLast (S.comap η)
    (fun z => by simpa [incl] using show incl (η z) ∈ S from mem_of_loop (S.comap incl.1) (hS.preimage incl.2) h (η z)) h'

variable [TopologicalSpace P]

theorem ext_incl [T2Space P] {f f' : ProSurface g (n + 1 + 1) → P} (h : ∀ x, f (incl (loop x)) = f' (incl (loop x)))
    (h' : f cusp = f' cusp) (hm : ∀ a b, f (a * b) = f a * f b := by simp)
    (hm' : ∀ a b, f' (a * b) = f' a * f' b := by simp) (hc : Continuous f := by fun_prop)
    (hc' : Continuous f' := by fun_prop) : ∀ z, f z = f' z :=
  mem_of_incl ((MonoidHom.mk' f hm).eqLocus (.mk' f' hm')) (isClosed_eq hc hc') h h'

variable [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]

def adjoin (f : ProSurface g (n + 1) →ₜ* P) (s : P) : ProSurface g (n + 1 + 1) →ₜ* P :=
  Completion.lift (TripodMap.glue (f.1.comp η) (f cusp * s⁻¹) s (inv_mul_cancel_right ..))

@[simp] theorem adjoin_incl (f : ProSurface g (n + 1) →ₜ* P) (s) : ∀ z, adjoin f s (incl z) = f z :=
  Completion.ext fun z => by
    rw [incl, hat_η, adjoin, Completion.lift_η]
    exact TripodMap.glue_splitLast ..

@[simp] theorem adjoin_cusp (f : ProSurface g (n + 1) →ₜ* P) (s) : adjoin f s cusp = s :=
  (Completion.lift_η ..).trans (TripodMap.glue_y ..)

def widen : Aut (ProSurface g (n + 1)) →* Aut (ProSurface g (n + 1 + 1)) :=
  .mk' (fun β => .ofBijective (adjoin (incl.comp β.hom) cusp) (bijective_iff_has_inverse.2
    ⟨adjoin (incl.comp β⁻¹.hom) cusp, ext_incl (by simp) (by simp), ext_incl (by simp) (by simp)⟩))
    fun _ _ => Aut.ext (ext_incl (by simp) (by simp))

variable (β : Aut (ProSurface g (n + 1)))

@[simp] theorem widen_incl (z) : widen β (incl z) = incl (β z) := adjoin_incl (incl.comp β.hom) cusp z

@[simp] theorem widen_cusp : widen β cusp = cusp := adjoin_cusp (incl.comp β.hom) cusp

@[simp] theorem proj_widen : ∀ z, proj (widen β z) = β (proj z) := ext_incl (by simp) (by simp)

@[simp] theorem widen_inv_incl (z) : (widen β)⁻¹ (incl z) = incl (β⁻¹ z) := by rw [← map_inv, widen_incl]

@[simp] theorem widen_inv_cusp : (widen β)⁻¹ cusp = cusp := by rw [← map_inv, widen_cusp]

@[simp] theorem proj_widen_inv (z) : proj ((widen β)⁻¹ z) = β⁻¹ (proj z) := by rw [← map_inv, proj_widen]

open RegularWreathProduct in
theorem mem_range_of_commute {v : ProSurface g (n + 1)} (hv : v ≠ 1) {k} (h : incl v * k = k * incl v) :
    k ∈ Set.range incl := by
  classical
  refine mem_of_finite_quotients (isCompact_range incl.2).isClosed fun G₁ _ _ _ _ q₁ _ => by_contra fun hk =>
    hv (eq_of_finite_quotients fun G₂ _ _ _ _ q₂ _ => ?_)
  suffices ∀ (G : Type) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G] (q : _ →ₜ* G)
      (H : Subgroup G), (∀ z, q (incl z) ∈ H) → q k ∉ H → q (incl v) = 1 by
    simpa using congrArg Prod.snd (this _ (q₁.prod (q₂.comp proj)) ((incl.1.range.map q₁.1).comap (.fst _ _))
      (fun z => ⟨_, ⟨z, rfl⟩, rfl⟩) hk)
  intro G _ _ _ _ q H hH hk
  let : TopologicalSpace (G ≀ᵣ G) := ⊥
  have : DiscreteTopology (G ≀ᵣ G) := ⟨rfl⟩
  obtain ⟨f, hf, hc⟩ : ∃ f : _ →ₜ* G ≀ᵣ G, (∀ z, f (incl z) = inl (q (incl z))) ∧
      f cusp = ⟨fun x => (if x ∈ H then x⁻¹ else 1) * if (q cusp)⁻¹ * x ∈ H then x else 1, q cusp⟩ :=
    ⟨adjoin (.comp ⟨inl, continuous_of_discreteTopology⟩ (q.comp incl)) _, adjoin_incl _ _, adjoin_cusp ..⟩
  let m : G ≀ᵣ G := ⟨fun x => if x ∈ H then (q (incl v))⁻¹ else 1, 1⟩
  have right : ∀ z, (f z).2 = q z := ext_incl (by simp [hf]) (by simp [hc])
  let R : G ≀ᵣ G →* G ≀ᵣ G := .mk' (fun p => ⟨fun x => p.1 (x * q (incl v)), p.2⟩) fun _ _ => by
    ext <;> simp [mul_assoc]
  have key : ∀ z, R (f z) = inn m (f z) := by
    refine ext_incl (fun x => ?_) ?_
    · ext <;> simp [R, m, hf, H.mul_mem_cancel_left (inv_mem (hH _)), -mul_ite, -ite_mul]
    · ext x
      · by_cases a : x ∈ H <;> by_cases b : (q cusp)⁻¹ * x ∈ H <;>
          simp [R, m, hc, ← mul_assoc, H.mul_mem_cancel_right (hH v), a, b]
      · simp [R, m]
  have e : (f k).1 1 = (f k).1 (q (incl v)) := by simpa [hf] using congr((f $h).1 (q (incl v)))
  simpa [R, m, right, hk, ← e] using congr($(key k).1 1)

theorem eq_of_conj_eq {v : ProSurface g (n + 1)} (hv : v ≠ 1) {a b} (h : a * incl v * a⁻¹ = b * incl v * b⁻¹)
    (hp : proj a = proj b) : a = b := by
  obtain ⟨z, hz⟩ := mem_range_of_commute hv (k := a⁻¹ * b) (by simpa [mul_assoc] using congr(a⁻¹ * $h * b))
  obtain rfl : z = 1 := by simpa [hp] using congr(proj $hz)
  exact inv_mul_eq_one.1 (by simp [← hz])

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Stability
