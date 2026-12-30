import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Places
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.Mixed
noncomputable section
namespace ArtinSoluble.C.Mix
open Lines
open PadicHodge (Qp Γ)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K : LimitField p} {S T : Set (Place p)} {w : Place p}
  (hp : p ≠ 2) (ht : t.Good) (hK : t.Over K)
include ht hK

theorem exists_imagQuad : ∃ E : ImagQuad p, K ≤ E.E := by
  refine ⟨⟨B.E.comap (toAbsoluteGalois p).toMonoidHom (toAbsoluteGalois p).continuous, fun g (h : toAbsoluteGalois p g = 1) => show toAbsoluteGalois p g ∈ B.E by simp [h],
    (Subgroup.index_comap_of_surjective _ fun g => ⟨ofAbsGaloisRat p g, by simp⟩).trans B.index, ?_, B.place 1, B.place_mem 1,
    fun g h => B.split _ (B.char_inducedPlace 1) ((Place.bijOn_ofQ _).1.1 h)⟩, fun g h => ht.le_E (hK g h)⟩
  intro g (h : toAbsoluteGalois p _ ∈ B.E.toSubgroup)
  have : toAbsoluteGalois p (complexConjugation p) ∉ B.E.toSubgroup := by simpa [complexConjugation] using B.imaginary
  simp only [map_mul, map_inv, Subgroup.mul_mem_iff_of_index_two B.index, inv_mem_iff] at h; tauto

omit ht hK in
theorem exists_deep (hT : IsLevel K T) : ∃ q : Marked p, IsNew K T fun _ : Fin 1 => q := by
  obtain ⟨q, hq, -, -, new, -, he, -⟩ := chebotarev hT.toIsPrimeSet (one_mem K) Set.countable_empty
  exact ⟨q, fun _ => ⟨hq, (hq.isFrob.isDeep_iff hq.moving.not_mem_pPlaces).2 (he.trans (map_one _))⟩, fun _ => by simpa using new 1,
    fun _ _ _ _ _ => Subsingleton.elim ..⟩

include hp

theorem exists_thetaZeroGerms_ne : ∃ U, IsLevel K.toSubgroup U ∧ (∀ w ∈ U \ pPlaces p, w.IsDeep K) ∧ (etale t U).Nonempty ∧
    ∃ l ∈ V t K U, l ≠ 1 ∧ (t.HasPole K U → ∃ r, nPrimes K.toSubgroup (etale t U) = r + 1 ∧ (thetaZeroGerms t K U 1 l).coeff r ≠ 0) := by
  obtain ⟨E, hE⟩ := exists_imagQuad ht hK
  obtain ⟨q, hq⟩ := exists_deep (isLevel_pPlaces K.toSubgroup)
  have m := Bundle.mem_primes K.toSubgroup (fun _ : Fin 1 => q) 0
  obtain ⟨U, l, sub, hU, deep, -, z, ne, det⟩ := exists_det_ne_zero hp hE ht hK (C.Lev.primeSet K _) (fun _ => C.Lev.deep_of_mem hq)
    ⟨_, m⟩ (stable_mixed ht hK) mixed_subset
  have nc : q.w ∉ above p t.conn := fun h => hq.not_mem 0 (conn_subset h)
  refine ⟨U, hU, deep, ⟨_, sub m, nc⟩, l, fun w h => z w (conn_subset (mixed_subset h)) h,
    fun e => by simpa [e] using ne _ (sub m) fun h => nc (mixed_subset h), fun ⟨r, w, R, u, hw, hu, H⟩ => ⟨r, ?_, ?_⟩⟩
  · have pe {v u : Place p} (h : v ∈ u.prime K) : v.prime K = u.prime K := Place.prime_eq_of_mem h
    refine Set.ncard_eq_of_bijective (fun i h => (w ⟨i, h⟩).prime K) ?_ (fun i h => ⟨_, hw.mem _, rfl⟩) fun i j a b e =>
      congrArg Fin.val ((hw.bij _ (hw.mem ⟨i, a⟩)).unique (Place.mem_prime_self _ _) (e.le (Place.mem_prime_self _ _)))
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨i, h, -⟩ := hw.bij v hv
    exact ⟨i, i.2, (pe h).symm⟩
  obtain ⟨b, e : thetaZeroGerms t K U 1 l = _, hb⟩ := H l fun w h g i hi => by simp [z w (conn_subset (mixed_subset h)) h i (w.I_le_D hi)]
  rw [e, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, hb]
  exact mul_ne_zero (by rintro rfl; simp at hu) ((map_ne_zero emb).2 (det r w hw R))

theorem exists_two_directions (hS : IsLevel K S) : ∃ (U : Set (Place p)) (l m : Dir p (Cl K.toSubgroup U)), Wide t K U ∧ l ∈ V t K U ∧
    (∀ w ∈ U \ pPlaces p, w.IsDeep K) ∧ (∀ w ∈ S, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ m (toCl _ U g) = .ofAdd 1) ∧
    ∀ D ∈ special t, ∃ g h : K.toSubgroup, ↑g ∈ D ∧ ↑h ∈ D ∧ l (toCl _ U g) = .ofAdd 1 ∧ m (toCl _ U g) = 1 ∧ m (toCl _ U h) = .ofAdd 1 := by
  obtain ⟨E, hE⟩ := exists_imagQuad ht hK
  have hP := isLevel_pPlaces K.toSubgroup
  obtain ⟨T, l, m, hT, dT, -, m1, lm⟩ := C.Lev.exists_torus hp hE hS
  obtain ⟨q, hq⟩ := exists_deep hT
  have mq := Bundle.mem_primes K.toSubgroup (fun _ : Fin 1 => q) 0
  have hT' := Bundle.level hT fun _ : Fin 1 => q
  obtain ⟨X, hX, dX, ho⟩ := Aux.exists_onto (𝒜 := .univ) hp (E.complex.mono hE) hT' (.of_mul fun g hg => ⟨g, hg, trivial, trivial⟩)
  obtain ⟨Y, hY, dY, wide⟩ := Aux.exists_onto_class hp (E.complex.mono hE) hP 1 (map_one _)
  have et := primeSet_etale ht hK hT
  obtain ⟨n, v, hv⟩ := et.exists_reps
  obtain ⟨f, hf, -⟩ := (hq.deep 0).exists_coords
  obtain ⟨F, F1, F2, F3⟩ := ho (Sum.elim v fun _ : Fin 1 => q.w) (Sum.rec (fun j => .inl (hv.mem j).1) fun _ => .inr mq)
    (Bundle.inj_sum hq hT.stable (fun j => (hv.mem j).1) hv.inj)
    (Sum.rec (fun j => (l.comp (toCl _ T)).comp ⟨Subgroup.inclusion inf_le_right, continuous_subtype_val.subtype_mk _⟩) fun _ =>
      (Aux.mulHom (.fst ℤ_[p] ℤ_[p]) continuous_fst).comp f)
  let U := T ∪ primes K (fun _ : Fin 1 => q) ∪ X ∪ Y
  obtain ⟨l', el⟩ := C.Lev.IsHom.exists_dir (S := U) (h := fun g => (F g).toAdd) ⟨by simp, F.continuous, fun w h => F3 w fun k => h (.inl k)⟩
  obtain ⟨m', em⟩ := ((C.Lev.isHom_dir m).mono (T := U) fun w h => .inl (.inl (.inl h))).exists_dir
  have nc {w} (h : w ∈ primes K fun _ : Fin 1 => q) : w ∉ above p t.conn := fun k => (C.Lev.deep_of_mem hq h).1.not_mem_pPlaces (conn_subset k)
  refine ⟨U, l', m', ⟨(hT'.union hX.primeSet).union hY.primeSet, ⟨_, .inl (.inl (.inr mq)), nc mq⟩, Y, fun _ => .inr, wide⟩,
    fun w h g hg => (el g).trans (F2 w (hT'.pPlaces_subset (conn_subset (mixed_subset h))) ?_ g hg), ?_, by simpa only [em, ofAdd_toAdd] using m1, ?_⟩
  · rintro (j | j) k
    · obtain ⟨a, ha, rfl⟩ := k
      exact (et.stable a ha _ (hv.mem j)).2 (mixed_subset h)
    · exact nc (Set.mem_iUnion.2 ⟨j, k⟩) (mixed_subset h)
  · rintro w ⟨((h | h) | h) | h, k⟩
    exacts [dT w ⟨h, k⟩, C.Lev.deep_of_mem hq h, dX w h, dY w h]
  simp only [el, em, ofAdd_toAdd]
  rintro _ (rfl | ⟨w, hw, rfl⟩)
  · obtain ⟨_, h, -, a, -, -, -, b⟩ := lm _ (.inl rfl)
    have d := Bundle.τ_smul (hq.deep 0)
    obtain ⟨u, u1, u2⟩ := τ_mem_inertiaOff (hq.deep 0) (hq.deep 0).moving.not_mem_pPlaces
    exact ⟨_, h, Place.eps_eq_one_of_mem_I u1 u2, a, (F1 (.inr 0) _ d).trans (congrArg (·.toAdd.1) (hf ⟨_, d, Subtype.prop _⟩ (Bundle.coe_τ (hq.deep 0)))),
      (C.Lev.isHom_dir m).tau_eq (hq.deep 0) (hq.not_mem 0), b⟩
  · obtain ⟨g, h, a, b, c, d, -, e⟩ := lm _ (.inr ⟨w, hw.1, rfl⟩)
    obtain ⟨j, x, hx, rfl⟩ := hv.surj w ⟨hT.pPlaces_subset hw.1, hw.2⟩
    lift x to K.toSubgroup using hx
    have : F (x⁻¹ * g * x) = l (toCl _ T (x⁻¹ * g * x)) := F1 (.inl j) (x⁻¹ * g * x) (Place.mem_D_smul.1 a)
    exact ⟨g, h, a, b, by simpa [c] using this, d, e⟩

end ArtinSoluble.C.Mix
