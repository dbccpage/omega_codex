import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.Staircase
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.DifferentialOperator
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.CauchyFantappieSymbol

noncomputable section
open Filter Topology Set Metric

namespace ArtinSoluble.Z.K.DolbeaultComparison

open Matrix

variable {V I ι : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [Fintype ι] {O : Set V} {x z : V} {d : ℕ}
  {e : Fin d → V} {δ : ℝ} {F G : V → ℂ}

theorem koszul_cauchyFantappie_eq_zero {a : I → SmoothFunctionRing V} {t : I → Fin d → ℂ} (w : Fin d → ℂ) (h : ∀ i, a i z = t i ⬝ᵥ w) {s} (hs : s.length = d + 1) :
    kos a (fun s => algebraMap ℂ _ (cf t s)) s z = 0 := by
  obtain ⟨v, rfl⟩ := exists_ofFn hs
  rw [kos, koszulDiff_ofFn, ← (exists_mulVec_eq_zero_iff (M := of fun i => vecCons (a (v i) z) (t (v i)))).1
    ⟨vecCons (-1) w, by simp, funext fun i => by simp [mulVec, h]⟩, det_succ_column_zero]
  simp [submatrix, mul_assoc]

theorem sum_det' (t : Fin d → ι → Fin d → ℂ) (g : Fin d → ι → ℂ) :
    ∑ f : Fin d → ι, (of fun i j => t i (f i) j).det * ∏ i, g i (f i) = (of fun i j => ∑ k, g i k * t i k j).det := by
  rw [show (fun i j => ∑ k, g i k * t i k j) = fun i => ∑ k, g i k • t i k by ext; simp]
  exact ((detRowAlternating (R := ℂ)).toMultilinearMap.map_sum (fun i k => g i k • t i k) |>.trans (Finset.sum_congr rfl fun f _ =>
    (MultilinearMap.map_smul_univ _ _ _).trans (mul_comm _ _))).symm

theorem sum_det (t : ι → Fin d → ℂ) (g : Fin d → ι → ℂ) :
    ∑ f : Fin d → ι, (of fun i j => t (f i) j).det * ∏ i, g i (f i) = (of fun i j => ∑ k, g i k * t k j).det := sum_det' (fun _ => t) g

theorem res_cauchyFantappie_eq_factorial_mul_jacobian {σ : ι → SmoothFunctionRing V} {t : ι → Fin d → ℂ} {τ : Fin d → SmoothFunctionRing V} (h : ∀ j v, db v (τ j) z = ∑ i, db v (σ i) z * t i j) :
    res e σ (fun s _ => cf t s) z = d.factorial * jac e τ z := by
  have : ∀ τ, jac e τ z = ∑ π : Equiv.Perm (Fin d), π.sign * ∏ i, db (e (π i)) (τ i) z := fun τ => by
    rw [jac_apply, ← det_transpose, det_apply']; rfl
  conv_lhs => simp only [res, cauchyFantappie_ofFn_eq_det, this, Finset.mul_sum, mul_left_comm (det _)]
  rw [Finset.sum_comm, Finset.sum_eq_card_nsmul (b := jac e τ z) fun π _ => ?_]
  · simp [Fintype.card_perm]
  rw [← Finset.mul_sum, sum_det t fun i k => db (e (π i)) (σ k) z, ← Equiv.Perm.sign_symm, ← det_permute, jac_apply, ← det_transpose]
  congr 1; ext; simp [h]

section
variable {σ a : I × ι → SmoothFunctionRing V} {c : List (I × ι) → SmoothFunctionRing V} (hO : IsOpen O) (ha : ∀ i, ∀ z ∈ O, ∀ v, db v (a i) z = 0)
  (hol : ∀ s, s.length = d → ∀ z ∈ supp σ s, ∀ v, db v (c s) z = 0) (cl : ∀ s, s.length = d + 1 → ∀ z ∈ supp σ s, kos a c s z = 0)
include hO ha hol cl

theorem stair_closed {l} (one : ∀ x, .inl x ∈ l → ∀ z ∈ O, ∑ k, σ (x, k) z * a (x, k) z = 1) (hl : List.length l = d + 1) :
    koszulCoboundary₂ (tot db) (stair σ d c) l ∈ van O := fun z hz => by
  rw [← stair_kos hO ha one (fun s e z _ => hol s e z) hl hz, stair_congr (c' := 0) hO (fun s e z _ => cl s e z) hz, ← staircaseLinearMap_apply, map_zero]; rfl

theorem res_vertex (one : ∀ x, ∀ z ∈ O, ∑ k, σ (x, k) z * a (x, k) z = 1) (e : Fin d → V) (x y : I) : ∃ f ∈ im db ⊥ (van O) (.ofFn e), ∀ z,
    res e (fun k => σ (x, k)) (fun s => c (s.map (x, ·))) z - res e (fun k => σ (y, k)) (fun s => c (s.map (y, ·))) z = f z :=
  ⟨_, Submodule.smul_mem _ ((-1) ^ d) (foot_sub (fun _ => stair_closed hO ha hol cl fun x _ => one x) x y List.length_ofFn), fun z => by
    simp [foot_eq e (hol · · z), ← mul_sub, ← mul_assoc, ← mul_pow]⟩
end

theorem jac_sub (hO : IsOpen O) {a τ τ' : Fin d → SmoothFunctionRing V} (ha : ∀ i, ∀ z ∈ O, ∀ v, db v (a i) z = 0) (h : ∀ z ∈ O, ∑ k, τ k z * a k z = 1)
    (h' : ∀ z ∈ O, ∑ k, τ' k z * a k z = 1) : jac e τ - jac e τ' ∈ im db ⊥ (van O) (.ofFn e) := by
  obtain ⟨f, hf, k⟩ := res_vertex (σ := fun y : Bool × _ => bif y.1 then τ y.2 else τ' y.2) (a := fun y => a y.2)
    (c := fun s => algebraMap ℂ _ (cf (d := d) (fun y => Pi.single y.2 1) s)) hO (fun _ => ha _) (by simp)
    (fun s e z _ => koszul_cauchyFantappie_eq_zero (a · z) (by simp) e) (Bool.forall_bool.2 ⟨h', h⟩) e true false
  rw [← Submodule.smul_mem_iff _ (s := (d.factorial : ℂ)) (mod_cast d.factorial_ne_zero)]
  convert hf
  ext z
  have := fun τ => res_cauchyFantappie_eq_factorial_mul_jacobian (e := e) (z := z) (σ := τ) (τ := τ) (t := fun k => Pi.single k 1) (by simp [Pi.single_apply])
  simp only [← k, cauchyFantappie_map, SmoothFunctionRing.smul_apply, SmoothFunctionRing.sub_apply, mul_sub, ← this]; rfl

structure IsHol (U : I → Set V) (d : ℕ) (c : List I → V → ℂ) : Prop where
  hol : ∀ s, s.length = d → AnalyticOnNhd ℂ (c s) (meet U s)
  cocycle : ∀ s, s.length = d + 1 → ∀ z ∈ meet U s, cob (c · z) s = 0

theorem IsHol.map {I' : Type} {U : I → Set V} {c} (h : IsHol U d c) (π : I' → I) : IsHol (fun i => U (π i)) d fun s => c (s.map π) :=
  ⟨fun s e => meet_map (U := U) π s ▸ h.hol _ (by simpa), fun s e z hz => (cob_map π (c · z) s).symm.trans (h.cocycle _ (by simpa) z (by rwa [meet_map]))⟩

def Near (σ : I → SmoothFunctionRing V) (d : ℕ) (c : List I → V → ℂ) (f : List I → SmoothFunctionRing V) : Prop := ∀ s, s.length = d → ∀ z ∈ supp σ s, f s =ᶠ[𝓝 z] c s

section
variable {U : I → Set V} {c : List I → V → ℂ} {σ : I → SmoothFunctionRing V} {f : List I → SmoothFunctionRing V} (h : IsHol U d c) (sub : ∀ i, tsupport (σ i) ⊆ U i)
include h sub

theorem IsHol.exists_near : ∃ f, Near σ d c f := by
  choose! f hf using fun s e => exists_ext (isClosed_supp σ s) fun z hz => h.hol s e z fun i m => sub i (hz i m)
  exact ⟨f, hf⟩

theorem IsHol.near_hol (n : Near σ d c f) (s) (e : s.length = d) (z) (hz : z ∈ supp σ s) (v) : db v (f s) z = 0 :=
  dbar_eq_zero_of_differentiableAt₂ (n s e z hz) (h.hol s e z fun i m => sub i (hz i m)).differentiableAt

theorem IsHol.near_cl (n : Near σ d c f) (s) (e : s.length = d + 1) (z) (hz : z ∈ supp σ s) : kos 1 f s z = 0 :=
  kos_one.trans ((cob_congr fun t a b => (n t (by omega) z (meet_anti a hz)).eq_of_nhds).trans (h.cocycle s e z fun i m => sub i (hz i m)))
end

theorem IsHol.res_sub {U : ι → Set V} {c} (h : IsHol U d c) (hO : IsOpen O) {σ σ' : ι → SmoothFunctionRing V} (sub : ∀ i, tsupport (σ i) ⊆ U i)
    (sub' : ∀ i, tsupport (σ' i) ⊆ U i) (one : ∀ z ∈ O, ∑ k, σ k z = 1) (one' : ∀ z ∈ O, ∑ k, σ' k z = 1) (e : Fin d → V) :
    ∃ f ∈ im db ⊥ (van O) (.ofFn e), ∀ z, res e σ c z - res e σ' c z = f z := by
  have h := h.map (Prod.snd (α := Bool))
  have s : ∀ y : Bool × ι, tsupport ⇑(bif y.1 then σ y.2 else σ' y.2) ⊆ U y.2 := by simp [sub, sub']
  obtain ⟨g, n⟩ := h.exists_near s
  obtain ⟨f, hf, k⟩ := res_vertex hO (by simp) (h.near_hol s n) (h.near_cl s n) (by simp +contextual [one, one']) e true false
  refine ⟨f, hf, fun z => ?_⟩
  rw [← k]
  congr 1 <;> exact res_congr fun s e hz => by rw [(n _ (by simpa) z (by rwa [supp, meet_map])).eq_of_nhds]; simp [Function.comp_def]

theorem piola_jacobian_mem_image_dbar {τ : Fin d → SmoothFunctionRing V} (k) (h : τ k ∈ van O) : jac e τ ∈ im db ⊥ (van O) (.ofFn e) := by
  have step : ∀ {n} (τ : Fin (n + 1) → SmoothFunctionRing V) {y}, (∀ l, koszulCoboundary₂ db y l = 0) → (∀ e, y (.ofFn e) = jac e (Fin.tail τ)) →
      ∀ e, koszulCoboundary₂ db (fun t => τ 0 * y t) (.ofFn e) = jac e τ := fun τ y cl hy e => by
    rw [← sub_zero (koszulCoboundary₂ _ _ _), ← mul_zero (τ 0), ← cl (.ofFn e), koszulDiff_ofFn, koszulDiff_ofFn, jac, det_succ_row_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hy, wd_mul, jac, submatrix, of_apply, Fin.tail, Algebra.smul_def, map_pow, map_neg, map_one]; ring
  have ex : ∀ {n} (τ : Fin n → SmoothFunctionRing V), ∃ y, (∀ l, koszulCoboundary₂ db y l = 0) ∧ ∀ e, y (.ofFn e) = jac e τ := fun {n} => by
    induction n with
    | zero => exact fun _ => ⟨1, fun l => koszulDifferential_mem (S := ⊥) (by simp), by simp [jac]⟩
    | succ n ih => exact fun τ => let ⟨y, a, b⟩ := ih (Fin.tail τ); ⟨_, fun _ => koszulDifferential_koszulDifferential wd_comm, step τ a b⟩
  obtain _ | d := d
  · exact k.elim0
  obtain ⟨y, a, b⟩ := ex (Fin.tail (τ ∘ Equiv.swap 0 k))
  have : jac e τ = ((Equiv.swap 0 k).sign : ℤ) • jac e (τ ∘ Equiv.swap 0 k) := by
    rw [jac, jac, zsmul_eq_mul, ← det_permute]; simp [submatrix]
  rw [this, ← step _ a b]
  exact zsmul_mem (koszulDifferential_mem fun v t _ _ m => mem_im m fun z hz => by simp [h z hz]) _

def ann (x : V) (δ : ℝ) : Set V := ball x (2 * δ) \ closedBall x δ
theorem isOpen_ann : IsOpen (ann x δ) := isOpen_ball.sdiff isClosed_closedBall

def triv (e : Fin d → V) (x : V) (δ : ℝ) : Submodule ℂ (V → ℂ) where
  carrier := {F | ∃ f ∈ im db ⊥ (van (ann x δ)) (.ofFn e), ∀ z ∈ ball x (2 * δ), F z = f z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨f, a, b⟩ ⟨g, c, d⟩ => ⟨f + g, add_mem a c, fun z h => congr($(b z h) + $(d z h))⟩
  smul_mem' := fun c _ ⟨f, a, b⟩ => ⟨c • f, Submodule.smul_mem _ c a, fun z h => congr(c * $(b z h))⟩

theorem triv_congr (h : F ∈ triv e x δ) (k : ∀ z ∈ ball x (2 * δ), G z = F z) : G ∈ triv e x δ :=
  let ⟨f, a, b⟩ := h; ⟨f, a, fun z hz => (k z hz).trans (b z hz)⟩

theorem exists_hol {K : Set V} (hK : IsClosed K) (h : AnalyticOnNhd ℂ F K) : ∃ f : SmoothFunctionRing V, ∀ z ∈ K, f z = F z ∧ ∀ v, db v f z = 0 :=
  (exists_ext hK h).imp fun _ k z hz => ⟨(k z hz).eq_of_nhds, fun _ => dbar_eq_zero_of_differentiableAt₂ (k z hz) (h z hz).differentiableAt⟩

theorem triv_mul (hG : AnalyticOnNhd ℂ G (closedBall x (2 * δ))) (h : F ∈ triv e x δ) : G * F ∈ triv e x δ := by
  obtain ⟨g, hg⟩ := exists_hol isClosed_closedBall hG
  obtain ⟨f, a, b⟩ := h
  exact triv_congr ((im_le (S := (triv e x δ).comap (LinearMap.mulLeft ℂ G ∘ₗ toFn))).2 ⟨bot_le, fun v hv m (hm : m ∈ van (ann x δ)) =>
    ⟨db v (g * m), mem_im hv fun z hz => by simp [hm z hz], fun z hz => by simp [wd_mul, hg z (ball_subset_closedBall hz)]⟩⟩ a)
    fun z hz => by simp [b z hz]

theorem triv_wd {f : SmoothFunctionRing V} (h : toFn f ∈ triv e x δ) (c v) : toFn (wd c v f) ∈ triv e x δ :=
  let ⟨_, a, b⟩ := h; ⟨_, im_map (wd c v) (by simp) (wd_van isOpen_ann v) (fun _ _ _ _ => wd_comm _ _ _) a,
    fun _ hz => wd_congr (eventually_of_mem (isOpen_ball.mem_nhds hz) b)⟩

theorem triv_jac {a : Fin d → V → ℂ} {τ τ' : Fin d → SmoothFunctionRing V} (ha : ∀ i, AnalyticOnNhd ℂ (a i) (closedBall x (2 * δ)))
    (h : ∀ z ∈ ann x δ, ∑ k, τ k z * a k z = 1) (h' : ∀ z ∈ ann x δ, ∑ k, τ' k z * a k z = 1) : toFn (jac e τ - jac e τ') ∈ triv e x δ := by
  choose b hb using fun i => exists_hol isClosed_closedBall (ha i)
  have hb := fun i z (hz : z ∈ ann x δ) => hb i z (ball_subset_closedBall hz.1)
  exact ⟨_, jac_sub (a := b) isOpen_ann (by simp +contextual [hb]) (by simp +contextual [hb, h]) (by simp +contextual [hb, h']), fun _ _ => rfl⟩

theorem exists_comb (σ : ι → SmoothFunctionRing V) {t : ι → V → ℂ} (h : ∀ i, AnalyticOnNhd ℂ (t i) (closedBall x δ ∩ tsupport (σ i))) :
    ∃ τ : SmoothFunctionRing V, ∀ z ∈ ball x δ, τ z = ∑ i, σ i z * t i z ∧ ∀ v, db v τ z = ∑ i, db v (σ i) z * t i z := by
  choose b hb using fun i => exists_hol (isClosed_closedBall.inter (isClosed_tsupport _)) (h i)
  refine ⟨∑ i, σ i * b i, fun z hz => ⟨?_, fun v => ?_⟩⟩ <;>
  · simp only [map_sum, SmoothFunctionRing.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases m : z ∈ tsupport (σ i)
    · simp [wd_mul, hb i z ⟨ball_subset_closedBall hz, m⟩, mul_comm (t i z)]
    · simp [wd_mul, wd_tsupport m, image_eq_zero_of_notMem_tsupport m]

theorem triv_cob {σ : ι → SmoothFunctionRing V} {b : List ι → V → ℂ} (one : ∀ z ∈ ann x δ, ∑ i, σ i z = 1)
    (h : ∀ s, s.length + 1 = d → AnalyticOnNhd ℂ (b s) (closedBall x (2 * δ) ∩ supp σ s)) :
    res e σ (cob b) ∈ triv e x δ := by
  obtain _ | d := d
  · exact ⟨0, by simp [res]⟩
  choose! f f1 f2 using fun s (l : s.length = d) => exists_hol (isClosed_closedBall.inter (isClosed_supp _ _)) (h s (by omega))
  let σ' := fun y : Unit × ι => σ y.2
  let g := fun s : List (Unit × ι) => f (s.map Prod.snd)
  have hol : ∀ s, s.length = d → ∀ z ∈ ball x (2 * δ), z ∈ supp σ' s → ∀ v, db v (g s) z = 0 :=
    fun s l z hz m => f2 _ (by simpa) z ⟨ball_subset_closedBall hz, by rwa [supp, meet_map]⟩
  have := foot_cob (M := van (ann x δ)) (N := van (ball x (2 * δ))) (fun l e => sub_van.2 fun z hz => stair_kos (σ := σ') (a := 1) (c := g) (l := l)
    isOpen_ann (by simp) (fun _ _ => by simpa using one) (fun s e z hz => hol s e z hz.1) e hz) () (List.length_ofFn (f := e)) (by
      cases d
      · exact fun z hz => by simpa [koszulCoboundary₂, stair] using hol [] rfl z hz nofun (e 0)
      · rw [koszulDifferential_congr fun t h _ => stair_none (fv_eq_none_of_subset fv_inr_eq h), koszulDifferential_zero]; exact zero_mem _)
  refine triv_congr (Submodule.smul_mem _ ((-1) ^ (d + 1)) ((im_le (N := van (ball x (2 * δ))) (S := (triv e x δ).comap toFn)).2
    ⟨fun f h => ⟨0, zero_mem _, h⟩, fun v hv m hm => ⟨_, mem_im hv hm, fun _ _ => rfl⟩⟩ this)) fun z hz => ?_
  rw [Pi.smul_apply, toFn_apply, foot_eq e fun s l m v => koszulDifferential_mem (S := LinearMap.ker ((ev z).toLinearMap ∘ₗ db v)) fun _ t a _ _ => by
    simpa using hol t (by omega) z hz (meet_anti a m) v, smul_eq_mul, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  refine res_congr fun s l m => ?_
  rw [kos_one, cob_map, cob_apply]
  exact cob_congr fun t a _ => by simp [g, Function.comp_def, f1 t (by omega) z ⟨ball_subset_closedBall hz, meet_anti a m⟩]

variable {J : Type} [Fintype J] [DecidableEq J] (o : Fin d ≃ J) {x : J → ℂ}

def bs (k : Fin d) : J → ℂ := Pi.single (o k) 1
def co (x : J → ℂ) (j : J) : SmoothFunctionRing (J → ℂ) := tr x (.mk (ContinuousLinearMap.proj (R := ℝ) j) (ContinuousLinearMap.contDiff _))
def cb (x : J → ℂ) (j : J) : SmoothFunctionRing (J → ℂ) := tr x (.mk (Complex.conjCLE.toContinuousLinearMap.comp (.proj j)) (ContinuousLinearMap.contDiff _))
@[simp] theorem co_apply {j z} : co x j z = z j - x j := rfl
@[simp] theorem conjCoord_apply {j z} : cb x j z = star (z j - x j) := rfl

theorem dirDeriv_coord {v j} : pd v (co x j) = v j • 1 := by
  ext; rw [co, ← translate_partialDeriv, tr_apply, partialDeriv_apply₂, SmoothFunctionRing.coe_mk, ContinuousLinearMap.fderiv]; simp
theorem dirDeriv_conjCoord {v j} : pd v (cb x j) = star (v j) • 1 := by
  ext; rw [cb, ← translate_partialDeriv, tr_apply, partialDeriv_apply₂, SmoothFunctionRing.coe_mk, ContinuousLinearMap.fderiv]; simp
@[simp] theorem dbar_coord_eq_zero {v j} : db v (co x j) = 0 := by ext; simp [wd_apply, dirDeriv_coord, ← mul_assoc]
@[simp] theorem del_conjCoord_eq_zero {v j} : dz v (cb x j) = 0 := by ext; simp [wd_apply, dirDeriv_conjCoord, ← mul_assoc]
@[simp] theorem del_coord {v j} : dz v (co x j) = v j • 1 := by ext; simp [wd_apply, dirDeriv_coord, ← mul_assoc]; ring
@[simp] theorem dbar_conjCoord {v j} : db v (cb x j) = star (v j) • 1 := by ext; simp [wd_apply, dirDeriv_conjCoord, ← mul_assoc]; ring
@[simp] theorem dbar_coord_pow_eq_zero {v j} {n : ℕ} : db v (co x j ^ n) = 0 := by induction n <;> simp [pow_succ, wd_mul, *]

theorem exists_inv (R : V → ℝ) {N : SmoothFunctionRing V} (h : ∀ z, N z = R z) {η : ℝ} (p : 0 < η) :
    ∃ g : SmoothFunctionRing V, ∀ z, (η ≤ R z → g z * N z = 1) ∧ ∃ u, ∀ c v, wd c v g z = u * wd c v N z := by
  obtain ⟨G, hG⟩ := exists_hol (F := fun s : ℂ => s⁻¹) (isClosed_le continuous_const Complex.continuous_re)
    fun s (h : η ≤ s.re) => analyticAt_inv (Complex.ne_zero_of_re_pos (p.trans_le h))
  have sR : ContDiff ℝ (⊤ : ℕ∞) R := by simpa [Function.comp_def, h] using Complex.reCLM.contDiff.comp N.smooth
  have sG := G.smooth.comp Complex.ofRealCLM.contDiff
  obtain rfl : N = ofReal R sR := SmoothFunctionRing.ext h
  refine ⟨.mk _ (sG.comp sR), fun z => ⟨fun l => by simp [hG (R z) l, (p.trans_le l).ne'], deriv (G ∘ Complex.ofRealCLM) (R z), fun c v => ?_⟩⟩
  have dR := (sR.differentiable (by simp) z).hasFDerivAt
  simp [wd_apply, partialDeriv_eq_of_hasFDerivAt₂ (f := .mk _ (sG.comp sR)) ((sG.differentiable (by simp) _).hasDerivAt.hasFDerivAt.comp z dR),
    partialDeriv_eq_of_hasFDerivAt₂ (f := ofReal R sR) (Complex.ofRealCLM.hasFDerivAt.comp z dR)]; ring

variable (x δ) in
def IsInv (m : J → ℕ) (τ : Fin d → SmoothFunctionRing (J → ℂ)) : Prop := ∀ z ∈ ann x δ, ∑ k, τ k z * (z (o k) - x (o k)) ^ (m (o k) + 1) = 1

theorem IsInv.lower {m n τ} (h : IsInv δ o x (m + n) τ) : ∃ τ', IsInv δ o x m τ' ∧ jac (bs o) τ' = (∏ j, co x j ^ n j) * jac (bs o) τ :=
  ⟨fun k => co x (o k) ^ n (o k) * τ k, fun z hz => h z hz ▸ Finset.sum_congr rfl fun k _ => by simp; ring, by
    rw [← o.prod_comp, jac, jac, ← det_mul_column]; simp [wd_mul]⟩

theorem IsInv.sub {m τ τ'} (h : IsInv δ o x m τ) (h' : IsInv δ o x m τ') : toFn (jac (bs o) τ - jac (bs o) τ') ∈ triv (bs o) x δ :=
  ⟨_, jac_sub (a := fun k => co x (o k) ^ (m (o k) + 1)) isOpen_ann (by simp) h h', fun _ _ => rfl⟩

theorem IsInv.kill {m τ} (h : IsInv δ o x m τ) (j) : co x j ^ (m j + 1) * jac (bs o) τ ∈ im db ⊥ (van (ann x δ)) (.ofFn (bs o)) := by
  obtain ⟨k, rfl⟩ := o.surjective j
  convert piola_jacobian_mem_image_dbar (O := ann x δ) (e := bs o) (τ := Function.update τ k (∑ k, τ k * co x (o k) ^ (m (o k) + 1) - 1)) k fun z hz => by simp [h z hz]
  rw [jac, ← smul_eq_mul, ← det_updateRow_sum _ k fun k => co x (o k) ^ (m (o k) + 1), jac]
  congr 1; ext i j : 1
  by_cases e : i = k <;> simp [e, wd_mul]

theorem IsInv.van {m τ} (h : IsInv δ o x m τ) (p : 0 < δ) : jac (bs o) τ ∈ van (ann x δ) := fun z hz => by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (show z ≠ x from fun e => hz.2 (e ▸ mem_closedBall_self p.le))
  simpa [sub_eq_zero, hj] using im_le.2 ⟨bot_le, fun v _ => wd_van isOpen_ann v⟩ (h.kill o j) z hz

theorem exists_isInv (p : 0 < δ) (x : J → ℂ) (m) : ∃ τ, (∀ η ≥ δ, IsInv η o x m τ) ∧ ∀ j,
    co x j * dz (Pi.single j 1) (jac (bs o) τ) - cb x j * db (Pi.single j 1) (jac (bs o) τ) = -(m j : ℂ) • jac (bs o) τ := by
  obtain ⟨g, hg⟩ := exists_inv (fun z => ∑ j, (‖z j - x j‖ ^ 2 / δ ^ 2) ^ (m j + 1))
    (N := ∑ j, (((δ : ℂ) ^ 2)⁻¹ • cb x j) ^ (m j + 1) * co x j ^ (m j + 1))
    (fun z => by simp [← mul_pow, ← Complex.conj_mul', div_eq_inv_mul]) one_pos
  refine ⟨fun k => g * (((δ : ℂ) ^ 2)⁻¹ • cb x (o k)) ^ (m (o k) + 1), fun η l z hz => ?_, fun j => ?_⟩
  · obtain ⟨j, hj⟩ := not_forall.1 (mt (dist_pi_le_iff p.le).2 fun h => hz.2 (h.trans l))
    rw [not_le, dist_eq_norm] at hj
    rw [← (hg z).1 (le_trans (one_le_pow₀ ((one_le_div (by positivity)).2 (by gcongr))) (Finset.single_le_sum
      (f := fun j => (‖z j - x j‖ ^ 2 / δ ^ 2) ^ (m j + 1)) (fun _ _ => by positivity) (Finset.mem_univ j))), ← o.sum_comp]
    simp [Finset.mul_sum, mul_assoc]
  obtain ⟨A, hA⟩ : ∃ A : ℂ → Submodule ℂ (SmoothFunctionRing (J → ℂ)), ∀ n f, f ∈ A n ↔ co x j * dz (Pi.single j 1) f - cb x j * db (Pi.single j 1) f = n • f :=
    ⟨Module.End.eigenspace (LinearMap.mulLeft ℂ (co x j) ∘ₗ dz _ - LinearMap.mulLeft ℂ (cb x j) ∘ₗ db _), fun _ _ => Module.End.mem_eigenspace_iff⟩
  have : SetLike.GradedMonoid A := {
    one_mem := by simp [hA]
    mul_mem := fun _ _ f g a b => by simp only [hA, wd_mul, Algebra.smul_def, map_add] at a b ⊢; linear_combination g * a + f * b }
  have a1 : ∀ i, co x i ∈ A (if i = j then 1 else 0) := fun i => by by_cases h : i = j <;> simp [hA, h]
  have a2 := fun i => SetLike.pow_mem_graded (A := A) (m i + 1) (Submodule.smul_mem _ ((δ : ℂ) ^ 2)⁻¹
    (show cb x i ∈ A (-if i = j then 1 else 0) by by_cases h : i = j <;> simp [hA, h]))
  have a3 : ∑ j, (((δ : ℂ) ^ 2)⁻¹ • cb x j) ^ (m j + 1) * co x j ^ (m j + 1) ∈ A 0 := sum_mem fun i _ => by
    simpa only [smul_neg, neg_add_cancel] using SetLike.mul_mem_graded (a2 i) (SetLike.pow_mem_graded (m i + 1) (a1 i))
  have a4 : g ∈ A 0 := (hA _ _).2 (SmoothFunctionRing.ext fun z => by
    obtain ⟨u, hu⟩ := (hg z).2
    have := congr($((hA _ _).1 a3) z)
    simp only [SmoothFunctionRing.sub_apply, SmoothFunctionRing.mul_apply, SmoothFunctionRing.smul_apply, hu] at this ⊢; linear_combination u * this)
  have a5 : ∀ {n f} i, f ∈ A n → db (Pi.single i 1) f ∈ A (n + if i = j then 1 else 0) := fun {n f} i h => by
    have := congrArg (db (Pi.single i 1)) ((hA _ _).1 h)
    rw [map_sub, wd_mul, wd_mul, _root_.map_smul] at this
    rw [hA, add_smul, ← this, wd_comm _ (Pi.single i 1) f, wd_comm (c' := Complex.I) (Pi.single j 1) (Pi.single i 1) f]
    by_cases h : i = j <;> simp [h, sub_add]
  rw [← hA, jac, ← det_transpose, det_apply]
  refine sum_mem fun π _ => Submodule.smul_of_tower_mem _ _ ?_
  have := SetLike.prod_mem_graded A _ _ (F := .univ) fun k _ => a5 (o (π k)) (SetLike.mul_mem_graded a4 (a2 (o k)))
  simpa [Finset.sum_add_distrib, ← Equiv.eq_symm_apply, bs] using this

theorem triv_mon (p : 0 < δ) {τ₀ m τ} (h₀ : IsInv δ o x 0 τ₀) (h : IsInv δ o x m τ) :
    toFn (op (mon m) (jac (bs o) τ₀) - (∏ j, (-1) ^ m j * (m j).factorial : ℂ) • jac (bs o) τ) ∈ triv (bs o) x δ := by
  induction m using multi_ind generalizing τ with
  | zero => simpa using h₀.sub o h
  | succ m j ih =>
    obtain ⟨τ₁, h₁, eig⟩ := exists_isInv o p x (m + Pi.single j 1)
    replace h₁ := h₁ δ le_rfl
    obtain ⟨τ₂, h₂, e⟩ := h₁.lower o
    have a := triv_wd (ih h₂) (-Complex.I) (Pi.single j 1)
    have b : toFn (db (Pi.single j 1) (cb x j * jac (bs o) τ₁)) ∈ triv (bs o) x δ :=
      ⟨_, mem_im (List.mem_ofFn.2 ⟨o.symm j, by simp [bs]⟩) fun z hz => by simp [h₁.van o p z hz], fun _ _ => rfl⟩
    rw [Finset.prod_congr rfl (g := fun i => (if i = j then -(m j + 1 : ℂ) else 1) * ((-1) ^ m i * (m i).factorial)) fun i _ => by
      by_cases h : i = j <;> simp [h, Nat.factorial_succ]; ring, Finset.prod_mul_distrib]
    generalize (∏ j, (-1) ^ m j * (m j).factorial : ℂ) = c at a ⊢
    refine triv_congr (add_mem a (Submodule.smul_mem _ c (add_mem b (Submodule.smul_mem _ (m j + 1 : ℂ) (h.sub o h₁))))) fun z _ => ?_
    have := congr($(eig j) z)
    rw [mon_succ, (poly_mon m).op_mul]
    simp [e, Pi.single_apply, wd_mul] at this ⊢
    linear_combination c * this

def HasRes (U : ι → Set (J → ℂ)) (c : List ι → (J → ℂ) → ℂ) (x : J → ℂ) (Q : (J → ℂ) → ℂ) : Prop :=
  ∀ᶠ δ in 𝓝[>] 0, ∀ σ : ι → SmoothFunctionRing (J → ℂ), (∀ i, tsupport (σ i) ⊆ U i) → (∀ z ∈ ann x δ, ∑ i, σ i z = 1) → ∀ τ, IsInv δ o x 0 τ →
    res (bs o) σ c - (d.factorial : ℂ) • toFn (op Q (jac (bs o) τ)) ∈ triv (bs o) x δ

variable {U : ι → Set (J → ℂ)} {c : List ι → (J → ℂ) → ℂ} {F Q : (J → ℂ) → ℂ}

theorem HasRes.of_polar {a W} (hW : W ∈ 𝓝 x) (hF : AnalyticAt ℂ F x) (ha : ∀ i, AnalyticAt ℂ (a i) x) (pol : Polar o F a x Q)
    (sym : HasSymbol (fun s => {f | AnalyticOnNhd ℂ f (W ∩ meet U s)}) (fun s => W ∩ meet U s) c F a) : HasRes o U c x Q := by
  obtain ⟨r, q, C, G, hC, hG, hQ, ev⟩ := pol
  obtain ⟨t, b, ht, t1, hb, hc⟩ := sym
  obtain ⟨η, p, H⟩ := nhds_basis_closedBall.eventually_iff.1 (Eventually.and hW <| hF.eventually_analyticAt.and <|
    (eventually_all.2 fun i => (ha i).eventually_analyticAt).and <| (eventually_all.2 fun i => eventually_all.2 fun j =>
      (hC i j).eventually_analyticAt).and <| (eventually_all.2 fun i => (hG i).eventually_analyticAt).and ev)
  filter_upwards [Ioo_mem_nhdsGT (half_pos p)] with δ ⟨p, l⟩ σ sub one τ₀ h₀
  choose hW hF ha hC hG e1 e2 using fun z (hz : z ∈ closedBall x (2 * δ)) => H (closedBall_subset_closedBall (by linarith) hz)
  have B := @ball_subset_closedBall _ _ x (2 * δ)
  obtain ⟨τ, hτ, -⟩ := exists_isInv o p x fun _ => r
  replace hτ := hτ δ le_rfl
  choose τ₁ v₁ d₁ using fun j => exists_comb σ fun i z hz => ht i j z ⟨hW z hz.1, by simpa using sub i hz.2⟩
  choose τ₂ v₂ d₂ using fun j => exists_comb τ fun i z hz => hC z hz.1 i j
  have s1 := triv_cob (e := bs o) one fun s e z hz => hb s e z ⟨hW z hz.1, fun i m => sub i (hz.2 i m)⟩
  have s2 := triv_mul hF (triv_jac (e := bs o) (τ := τ₁) (τ' := τ₂) (fun i z hz => ha z hz i) (fun z hz => by
      simp only [v₁ _ z hz.1, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, ← one z hz]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, mul_right_eq_self₀]
      exact or_iff_not_imp_right.2 fun h => t1 i z ⟨hW z (B hz.1), by simpa using sub i (subset_closure h)⟩) fun z hz => by
      simp only [v₂ _ z hz.1, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, ← e1 z (B hz.1)]; exact hτ z hz)
  have s3 := sum_mem fun j (_ : j ∈ Finset.univ) => triv_mul (fun z hz => hG z hz j) ⟨_, hτ.kill o j, fun _ _ => rfl⟩
  choose τ₃ h₃ e₃ using fun m : J → Fin (r + 1) => IsInv.lower o (δ := δ) (x := x) (τ := τ) (m := (m ·)) (n := (r - m ·))
    (by convert hτ; simp [Fin.is_le])
  have s4 := sum_mem fun m (_ : m ∈ Finset.univ) => Submodule.smul_mem _ (q m) (triv_mon o p h₀ (h₃ m))
  refine triv_congr (add_mem s1 (Submodule.smul_mem _ (d.factorial : ℂ) (sub_mem (add_mem s2 s3) s4))) fun z hz => ?_
  have r1 : res (bs o) σ c z = F z * (d.factorial * jac (bs o) τ₁ z) + res (bs o) σ (cob b) z := by
    rw [← res_cauchyFantappie_eq_factorial_mul_jacobian (d₁ · z hz), res_congr (c' := fun s z => F z * cf (t · · z) s + cob b s z) fun s e m => by
      obtain ⟨v, rfl⟩ := exists_ofFn e
      rw [cauchyFantappie_ofFn_eq_det]; exact hc v z ⟨hW z (B hz), fun i h => sub i (m i h)⟩]
    simp only [res, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have r2 : jac (bs o) τ₂ z = (of fun i j => C i j z).det * jac (bs o) τ z := by
    rw [← det_transpose, jac_apply, jac_apply, ← det_mul]; congr 1; ext; simp [d₂ _ z hz, Matrix.mul_apply, mul_comm]
  have r3 := congrArg (· * jac (bs o) τ z) (e2 z (B hz))
  rw [show Q = ∑ m, q m • mon (m ·) by ext; simp [hQ, mon]]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, Finset.sum_apply, toFn_apply, r1, r2, e₃, map_sum, _root_.map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, SmoothFunctionRing.sub_apply, SmoothFunctionRing.mul_apply, SmoothFunctionRing.smul_apply, SmoothFunctionRing.pow_apply, SmoothFunctionRing.prod_apply, co_apply, smul_eq_mul,
    add_mul, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, Finset.prod_mul_distrib, mul_assoc] at r3 ⊢
  linear_combination (d.factorial : ℂ) * r3

open Polynomial in
theorem HasRes.deriv (h : HasRes o U c x Q) (hc : IsHol U d c) (hQ : Poly Q) (v) :
    HasRes o U (fun s z => fderiv ℂ (c s) z v) x fun u => u ⬝ᵥ v * Q u := by
  filter_upwards [h] with δ h σ sub one τ hτ
  obtain ⟨g, n⟩ := hc.exists_near sub
  obtain ⟨q, q1, q2⟩ : ∃ q : (Fin d → ι) → (SmoothFunctionRing (J → ℂ))[X], (∀ f (t : ℂ), (q f).eval (algebraMap _ _ t) =
      jac (bs o) fun k => σ (f k) + t • dz v (σ (f k))) ∧ ∀ f, (q f).coeff 1 = dz v ((q f).coeff 0) := by
    let R : Subalgebra ℂ (SmoothFunctionRing (J → ℂ))[X] := {
      carrier := {q | q.coeff 1 = dz v (q.coeff 0)}
      mul_mem' := by simp +contextual [mul_coeff_one, wd_mul, mul_comm]
      add_mem' := by simp +contextual
      algebraMap_mem' := by simp }
    refine ⟨fun f => (of fun k j => C (db (bs o j) (σ (f k))) + X * C (db (bs o j) (dz v (σ (f k))))).det, fun f t => ?_,
      fun f => det_mem (S := R) fun k j => show _ = _ by simp [wd_comm v]⟩
    rw [← coe_evalRingHom, RingHom.map_det, jac]; congr 1; ext; simp; ring
  have q0 : ∀ f, (q f).coeff 0 = jac (bs o) fun k => σ (f k) := fun f => by simpa [coeff_zero_eq_eval_zero] using q1 f 0
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ f, C (g (.ofFn f)) * q f - C ((d.factorial : ℂ) • op Q (jac (bs o) τ)) := ⟨_, rfl⟩
  have ev : ∀ t : ℂ, toFn (P.eval (algebraMap _ _ t)) ∈ triv (bs o) x δ := fun t => by
    have s : ∀ i, tsupport ⇑(σ i + t • dz v (σ i)) ⊆ tsupport (σ i) := fun i => closure_minimal
      (Function.support_subset_iff'.2 fun z m => by simp [wd_tsupport m, image_eq_zero_of_notMem_tsupport m]) (isClosed_tsupport _)
    refine triv_congr (h _ (fun i => (s i).trans (sub i)) (fun z hz => ?_) τ hτ) fun z _ => ?_
    · have : dz v (∑ i, σ i) z = 0 := wd_of_const (c' := 1) (eventually_of_mem (isOpen_ann.mem_nhds hz) (by simpa using one))
      rw [map_sum, SmoothFunctionRing.sum_apply] at this
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, one z hz, this]
    rw [Pi.sub_apply, ← res_congr (c := (g ·)) fun l e m => (n l e z fun i k => s i (m i k)).eq_of_nhds]
    simp [hP, eval_finset_sum, q1, res]
  have cf : ∀ k, toFn (P.coeff k) ∈ triv (bs o) x δ := fun k => by
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ => ?_
    have : ∀ P : (SmoothFunctionRing (J → ℂ))[X], ∃ p : ℂ[X], p.coeff k = (φ ∘ₗ toFn) (P.coeff k) ∧ ∀ t, p.eval t = (φ ∘ₗ toFn) (P.eval (algebraMap _ _ t)) := by
      generalize φ ∘ₗ toFn = ψ
      refine fun P => P.induction_on' (fun _ _ ⟨p, a⟩ ⟨q, b⟩ => ⟨p + q, by simp [a, b]⟩) fun n a => ⟨monomial n (ψ a), ?_, fun t => ?_⟩
      · simp [coeff_monomial, apply_ite ψ]
      · rw [eval_monomial, eval_monomial, mul_comm a, ← map_pow, ← Algebra.smul_def, ψ.map_smul, mul_comm]; rfl
    obtain ⟨p, a, b⟩ := this P
    rw [zero_of_eval_zero p fun t => (b t).trans ((Submodule.mem_dualAnnihilator _).1 hφ _ (ev t))] at a
    exact a.symm
  refine triv_congr (sub_mem (triv_wd (cf 0) (-Complex.I) v) (cf 1)) fun z _ => ?_
  rw [Pi.sub_apply, res_congr (c' := fun s => dz v (g s)) fun s e m => by
    simp [wd_apply, ← mul_assoc, partialDeriv_eq_of_hasFDerivAt₂ (((hc.hol s e z fun i k => sub i (m i k)).differentiableAt.hasFDerivAt.restrictScalars ℝ).congr_of_eventuallyEq
      (n s e z m))]; ring]
  simp [hP, q2, q0, res, hQ.op_mul, wd_mul, Finset.sum_add_distrib, mul_comm (jac _ _)]; ring

end ArtinSoluble.Z.K.DolbeaultComparison
