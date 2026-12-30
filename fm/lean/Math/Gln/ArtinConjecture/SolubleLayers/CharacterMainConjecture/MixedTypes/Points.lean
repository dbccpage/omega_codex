import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.PointsOnArcs

noncomputable section
namespace ArtinSoluble.C.Mix
open Iwasawa System Expansion PowerSeries Lines
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}
  {χ : Z.Twist K}

theorem IsPt.ev_of (h : IsPt T χ) (hT : IsLevel K T) (g) : ev T W χ (of W (toCl _ T g)) = up χ g := (PointsOnArcs.spec W h hT).1 g

theorem IsPt.eq_ev (h : IsPt T χ) (hT : IsLevel K T) (f : Iwasawa W (Cl K.toSubgroup T) →ₐ[W] 𝕌 p)
    (e : ∀ g, f (of W (toCl _ T g)) = up χ g) : f = ev T W χ := (PointsOnArcs.spec W h hT).2.2 f e

theorem IsPt.norm_le (h : IsPt T χ) (hT : IsLevel K T) (x) : ‖ev T W χ x‖ ≤ 1 := (PointsOnArcs.spec W h hT).2.1 x

theorem IsPt.norm_lt (h : IsPt T χ) (hT : IsLevel K T) {x} (n : ¬ IsUnit x) : ‖ev T W χ x‖ < 1 := by
  have := System.zpFinite hT
  exact PointsOnArcs.norm_lt (h.norm_le hT) ((toCl_surjective _ _).forall.2 fun g => by rw [h.ev_of hT]; exact (PointsOnArcs.emb_sub _).trans_lt (h.pro g)) n

theorem IsPt.isCh (h : IsPt T χ) (hT : IsLevel K T) (fin : IsOfFinOrder χ) : IsCh T (up χ) := by
  have := System.zpFinite hT
  obtain ⟨F, e⟩ := PointsOnArcs.descend h
  obtain ⟨N, N0, k⟩ := PointsOnArcs.fin_iff.1 fin
  obtain ⟨o, n, hn⟩ := PointsOnArcs.of_fin (χ := F) (PointsOnArcs.fin_iff.2 ⟨N, N0, (toCl_surjective _ _).forall.2 fun g => by rw [e, k]⟩)
  have one : ∀ g, χ g = 1 → up χ g = 1 := fun g e => by simp [up, e]
  exact ⟨hT, Subgroup.isOpen_of_mem_nhds (g := 1) _ (Filter.mem_of_superset ((o.preimage (map_continuous (toCl K.toSubgroup T))).mem_nhds (by simp))
    fun g m => one g ((e g).symm.trans m)), ⟨n, MonoidHom.ext fun g => (map_pow (up χ) g _).symm.trans (one _ (by rw [map_pow, ← e, hn]))⟩,
    fun w n g m => one g (h.unr w n g m)⟩

theorem exists_up {ψ : K.toSubgroup →* (𝕌 p)ˣ} (h : IsCh T ψ) : ∃ χ, IsPt T χ ∧ IsOfFinOrder χ ∧ up χ = ψ := by
  obtain ⟨n, hn⟩ := h.pow_eq
  have n0 := pow_pos (Fact.out : p.Prime).pos n
  have pw : ∀ g, ψ g ^ p ^ n = 1 := fun g => DFunLike.congr_fun hn g
  choose a e using fun g => RingHom.mem_range.1 ((IsAlgClosed.splits _).mem_range_of_isRoot (Polynomial.X_pow_sub_C_ne_zero n0 (1 : Qp p))
    (i := emb) (x := (ψ g : 𝕌 p)) (by simpa [sub_eq_zero] using congrArg Units.val (pw g)))
  let f : K.toSubgroup →* Qp p := ⟨⟨a, emb.injective (by simp [e])⟩, fun _ _ => emb.injective (by simp [e])⟩
  have one : ∀ g, ψ g = 1 → f.toHomUnits g = 1 := fun g k => Units.ext (emb.injective (by simp [f, e, k]))
  have k : ∀ g, f.toHomUnits g ^ p ^ n = 1 := fun g => by rw [← map_pow, one _ (by rw [map_pow, pw])]
  exact ⟨⟨f.toHomUnits, continuous_of_continuousAt_one f.toHomUnits (Filter.EventuallyEq.continuousAt (y := 1) (Filter.mem_of_superset (h.isOpen.mem_nhds ψ.map_one) one))⟩,
    ⟨fun w n g m => one g (h.unr w n g m), fun g => PointsOnArcs.root_near (k g)⟩, PointsOnArcs.fin_iff.2 ⟨_, n0, k⟩, MonoidHom.ext fun g => Units.ext (e g)⟩

theorem IsPt.along_eq_zero (h : IsPt T χ) (hT : IsLevel K T) {n} (F : Fin n → fr.Form T W) (c : fr.Vec (𝕌 p))
    (Φ : MvPolynomial (Fin n) (Iwasawa W (Cl K.toSubgroup T))) (l : Dir p (Cl K.toSubgroup T))
    (z : ∀ ψ, IsPt T ψ → IsOfFinOrder (ψ / χ) → (∀ g, l (toCl _ T g) = 1 → ψ g = χ g) →
      Φ.eval₂ (ev T W ψ).toRingHom (fun j => val (F j) ψ c) = 0) :
    Φ.eval₂ (ser (ev T W χ) l) (fun j => along (F j) (ev T W χ) c l) = 0 := by
  have := System.zpFinite hT
  refine PointsOnArcs.eq_zero_one fun ξ fin => ?_
  obtain ⟨ψ, hψ, fin', e⟩ := PointsOnArcs.exists_twist h l ξ fin
  have lt := (PointsOnArcs.emb_sub _).trans_lt (PointsOnArcs.root_near ((PointsOnArcs.of_fin fin).2.choose_spec (.ofAdd 1)))
  obtain ⟨f, k, v⟩ := PointsOnArcs.exists_on_arc (h.norm_le (W := W) hT) l ξ lt
  obtain rfl := hψ.eq_ev hT f fun g => by rw [v, h.ev_of hT]; simp [up, e]
  rw [← z ψ hψ fin' fun g m => by simp [e, m]]
  clear z
  induction Φ using MvPolynomial.induction_on with
  | C x => simpa using k x
  | add _ _ a b => simpa using add_mem a b
  | mul_X Φ j a =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ← Prod.mk_mul_mk]
    refine mul_mem a ?_
    convert sum_mem fun g (_ : g ∈ Fintype.piFinset fun i => (c i).support) => mul_mem (PointsOnArcs.C_mem _ (∏ i, c i (g i))) (k (F j g)) using 1
    ext <;> simp [along, val, Gal.app, Prod.fst_sum, Prod.snd_sum, -map_prod]

variable (W) in
theorem exists_lambda (hT : IsLevel K T) : ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G) (_ : IsFiniteZpModule p G)
    (j : G →ₜ* Cl K.toSubgroup T), IsDomain (Iwasawa W G) ∧ IsIntegrallyClosed (Iwasawa W G) ∧ (push W j).toRingHom.IsIntegral ∧
    (∃ N : ℕ, N ≠ 0 ∧ ∀ g, ∃ h, j h = g ^ N) ∧
    ∀ χ x, IsPt T χ → (∀ ψ, OnBranch T χ ψ → IsOfFinOrder (ψ / χ) → ev T W ψ (push W j x) = 0) → x = 0 := by
  have := System.zpFinite hT
  have := Coef.dvr (p := p) (W := W)
  obtain ⟨n, q, s, qs, tor⟩ := IsFiniteZpModule.exists_torus (Cl K.toSubgroup T)
  have fin : ∀ g, IsOfFinOrder ((s (q g))⁻¹ * g) := fun g => (tor _).2 (by simp [qs])
  refine ⟨_, _, _, inferInstance, s, inferInstance, inferInstance, PointsOnArcs.push_integral s fun g => ⟨_, fin g⟩,
    ⟨Nat.card (CommGroup.torsion (Cl K.toSubgroup T)), Nat.card_pos.ne', fun g => ⟨q g ^ Nat.card (CommGroup.torsion (Cl K.toSubgroup T)), ?_⟩⟩, fun χ x h z => ?_⟩
  · rw [map_pow, ← inv_mul_eq_one, ← inv_pow, ← mul_pow]; exact congrArg Subtype.val (pow_card_eq_one' (G := CommGroup.torsion _) (x := ⟨_, fin g⟩))
  obtain ⟨F, hF⟩ := PointsOnArcs.descend h
  refine PointsOnArcs.eq_zero_torus (F.comp s) fun ξ fin => ?_
  obtain ⟨ψ, hψ, fin', e⟩ := PointsOnArcs.exists_twist h q ξ fin
  refine ⟨(ev T W ψ).comp (push W s), fun _ => hψ.norm_le hT _, fun a => ?_, z ψ ⟨hψ, fun g m => by simp [e, (tor _).1 m]⟩ fin'⟩
  obtain ⟨g, hg⟩ := toCl_surjective _ _ (s a)
  rw [AlgHom.comp_apply, push_of, ← hg, hψ.ev_of hT]; simp [up, e, ← hF, hg, qs]

end ArtinSoluble.C.Mix
