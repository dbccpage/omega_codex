import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.DerivationBound

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
section
variable {A n ι : Type} [CommRing A] [Fintype n] [DecidableEq n] (a b : ι → Matrix n n A)
def lgL (ζ : ι → Matrix n n A) : List ι → Matrix n n A
  | [] => 0
  | c :: l => ζ c - a c * ζ c * b c + a c * lgL ζ l * b c
theorem isLinearMap_lgL (l : List ι) : IsLinearMap A fun ζ => lgL a b ζ l := by
  induction l with
  | nil => exact ⟨fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩
  | cons c l ih => exact ⟨fun x y => by simp only [lgL, ih.1 x y, Pi.add_apply]; noncomm_ring, fun s x => by simp only [lgL, ih.2 s x, Pi.smul_apply, smul_add, smul_sub, mul_smul_comm, smul_mul_assoc]⟩
theorem trace_lgL_eq_zero (h : ∀ c, b c * a c = 1) (ζ) (l : List ι) : (lgL a b ζ l).trace = 0 := by
  have k (c Y) : (a c * Y * b c).trace = Y.trace := by rw [trace_mul_cycle, h, one_mul]
  induction l with
  | nil => exact trace_zero _ _
  | cons c l ih => simp only [lgL, trace_add, trace_sub, k, ih, sub_self, add_zero]
theorem lgL_map {B : Type} [CommRing B] (φ : A →+* B) (ζ : ι → Matrix n n A) (l : List ι) : lgL (fun c => (a c).map φ) (fun c => (b c).map φ) (fun c => (ζ c).map φ) l = (lgL a b ζ l).map φ := by
  induction l with
  | nil => exact (map_zero φ.mapMatrix).symm
  | cons c l ih => rw [lgL, ih]; simp only [lgL, ← RingHom.mapMatrix_apply, map_add, map_sub, map_mul]
theorem lgL_eq_zero_of_forall_eq_zero (ζ : ι → Matrix n n A) (l : List ι) (h : ∀ c ∈ l, ζ c = 0) : lgL a b ζ l = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [lgL, h c (by simp), ih fun d m => h d (by simp [m])]
theorem conj_invariant_of_vanishes_on_lgL (f : Matrix n n A →ₗ[A] A) (l : List ι) (d : l.Nodup) (h : ∀ ζ, f (lgL a b ζ l) = 0) : ∀ c ∈ l, ∀ Y, f (a c * Y * b c) = f Y := by
  classical
  induction l with
  | nil => simp
  | cons c l ih =>
    have k (Y) : f (a c * Y * b c) = f Y := by
      have := h (Pi.single c Y)
      rw [lgL, lgL_eq_zero_of_forall_eq_zero a b _ l fun e m => Pi.single_eq_of_ne (fun u : e = c => (List.nodup_cons.1 d).1 (u ▸ m)) _, Pi.single_eq_same, mul_zero, zero_mul, add_zero, map_sub, sub_eq_zero] at this
      exact this.symm
    exact List.forall_mem_cons.2 ⟨k, ih (List.nodup_cons.1 d).2 fun ζ => by simpa only [lgL, map_add, map_sub, k, sub_self, zero_add] using h ζ⟩
theorem derivation_prod_eq_lgL_mul {G : Type} [Group G] (ρ : G →* Matrix n n A) (D : G → Matrix n n A) (d : ∀ x y, D (x * y) = D x * ρ y + ρ x * D y) (g : ι → G) (ζ : ι → Matrix n n A)
    (h : ∀ c, D (g c) = ζ c * ρ (g c) - ρ (g c) * ζ c) (l : List ι) : D (l.map g).prod = lgL (fun c => ρ (g c)) (fun c => ρ (g c)⁻¹) ζ l * ρ (l.map g).prod := by
  induction l with
  | nil => simpa [lgL] using d 1 1
  | cons c l ih =>
    have k (P) : ρ (g c)⁻¹ * (ρ (g c) * P) = P := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    simp only [List.map_cons, List.prod_cons, d, h, ih, lgL, map_mul, add_mul, sub_mul, mul_assoc, k]
end
theorem exists_lgL_eq_of_trace_eq_zero {K n ι : Type} [Field K] [Fintype n] [DecidableEq n] (a b : ι → Matrix n n K) (h : ∀ c, a c * b c = 1) (l : List ι) (d : l.Nodup) (m : ∀ c, c ∈ l)
    (s : ∀ Z, (∀ c, Z * a c = a c * Z) → ∃ s, Z = scalar n s) (W : Matrix n n K) (w : W.trace = 0) : ∃ ζ, lgL a b ζ l = W := by
  by_contra u
  obtain ⟨f, f1, f2⟩ := (IsLinearMap.mk' _ (isLinearMap_lgL a b l)).range.exists_dual_map_eq_bot_of_notMem (x := W) u inferInstance
  have k := conj_invariant_of_vanishes_on_lgL a b f l d fun ζ => (Submodule.eq_bot_iff _).1 f2 _ ⟨_, ⟨ζ, rfl⟩, rfl⟩
  have t (Y) : f Y = ((of fun i j => f (single j i 1)) * Y).trace := by
    conv_lhs => rw [matrix_eq_sum_single Y]
    rw [trace_mul_comm]
    simp only [map_sum, trace, diag, mul_apply, of_apply, ← smul_eq_mul, ← map_smul, smul_single]
    simp
  obtain ⟨r, e⟩ := s (of fun i j => f (single j i 1)) fun c => ext_iff_trace_mul_right.2 fun Y => by
    rw [mul_assoc, ← t, mul_assoc, trace_mul_comm, mul_assoc, ← t, ← k c (m c) (Y * a c), mul_assoc, mul_assoc, h, mul_one]
  exact f1 (by rw [t, e, scalar_apply, ← smul_eq_diagonal_mul, trace_smul, w, smul_zero])
theorem LG_of_RP : FamiliesFromGenerators₂ → MovedFamilyDerivationProperty := by
  intro _ p _ X σ n _ _ _ _ ρ f M ρ' D ⟨f', z, _⟩ sc d h
  let κ : PS p (σ ⊕ X.I × n × n) →+* PS p σ := (MvPowerSeries.killCompl .inl).toRingHom
  have co (x I) : κ x I = x (I.mapDomain .inl) := congrArg x (Finsupp.embDomain_eq_mapDomain _ _)
  have zr (q) : (ρ' q).map κ = ρ q := Matrix.ext fun k l => funext fun I => (co _ I).trans (z q k l I).symm
  have ks : Function.Surjective κ := fun x => ⟨_, MvPowerSeries.killCompl_rename_app x⟩
  let K := FractionRing (PS p σ)
  have ij := IsFractionRing.injective (PS p σ) K
  have cl {ι : Type} [Finite ι] (ξ : ι → Matrix n n K) : ∃ u : K, u ≠ 0 ∧ ∃ η : ι → Matrix n n (PS p σ), (fun i => (η i).map (algebraMap _ K)) = u • ξ := by
    obtain ⟨u, hu⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (PS p σ)) fun j : ι × n × n => ξ j.1 j.2.1 j.2.2
    choose η e using hu
    exact ⟨_, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors u.2, fun i => of fun k l => η (i, k, l), funext fun i => Matrix.ext fun k l => (e (i, k, l)).trans (Algebra.smul_def _ _)⟩
  have iv {R : Type} [Monoid R] (Φ : X.Q →* R) (q) : Φ q * Φ q⁻¹ = 1 ∧ Φ q⁻¹ * Φ q = 1 := by simp [← map_mul]
  have rl (c) : M.z (.inr c) * M.x (some c) = M.z (.inl c) * M.z (.inr c) := by rw [loop_some_eq_conj]; group
  have rn : M.x none * ((List.finRange M.k).map fun c => M.z (.inl c)).prod = 1 := by rw [loop_none_eq_prod_inv, List.ofFn_eq_map, inv_mul_cancel]
  have dx (c) : D (M.z (.inl c)) = D (M.z (.inr c)) * ρ (M.z (.inr c))⁻¹ * ρ (M.z (.inl c)) - ρ (M.z (.inl c)) * (D (M.z (.inr c)) * ρ (M.z (.inr c))⁻¹) := by
    have := congrArg (D · * ρ (M.z (.inr c))⁻¹) (rl c)
    simp only [d.2, h, mul_zero, add_zero, add_mul, mul_assoc, (iv ρ _).1, mul_one] at this
    rw [loop_some_eq_conj, ← map_mul, mul_inv_cancel_right, map_mul] at this
    rw [mul_assoc, this, add_sub_cancel_right]
  have l0 := congrArg D rn
  rw [d.2, h, zero_mul, zero_add, derivation_map_one d, ((Group.isUnit _).map ρ).mul_right_eq_zero, derivation_prod_eq_lgL_mul ρ D d.2 _ _ dx, ((Group.isUnit _).map ρ).mul_left_eq_zero] at l0
  let φ := (algebraMap _ K).comp κ
  have mp (q) : (ρ' q).map φ = (ρ q).map (algebraMap _ K) := by rw [← zr]; rfl
  obtain ⟨u, u0, η, e1, e2⟩ := B.id_lift (Classical.arbitrary n) φ _ _ (isLinearMap_lgL (fun c => ρ' (M.z (.inl c))) (fun c => ρ' (M.z (.inl c))⁻¹) (List.finRange M.k))
    (isLinearMap_lgL (fun c => (ρ (M.z (.inl c))).map (algebraMap _ K)) (fun c => (ρ (M.z (.inl c))⁻¹).map (algebraMap _ K)) (List.finRange M.k)) (fun ξ => trace_lgL_eq_zero _ _ (fun c => (iv ρ' _).2) ξ _)
    (fun ξ => by simp only [← mp]; exact lgL_map _ _ φ ξ _)
    (exists_lgL_eq_of_trace_eq_zero _ _ (fun c => (iv ((algebraMap _ K).mapMatrix.toMonoidHom.comp ρ) _).1) _ (List.nodup_finRange _) List.mem_finRange fun Z hz => by
      obtain ⟨u, u0, η, e⟩ := cl fun _ : Unit => Z
      have e : (η ()).map (algebraMap _ K) = u • Z := congrFun e ()
      obtain ⟨s, r⟩ := sc (η ()) (mem_closed_submonoid_of_generators₂ M.B.pro M.B.fr ((Submonoid.centralizer {η ()}).comap (ρ.comp M.f)) (by
          have := IsClosed.preimage (t := {q | (fun k l I => (η () * ρ q - ρ q * η ()) k l I) = 0}) M.con.2.1
            (isClosed_eq (continuous_pi fun k => continuous_pi fun l => continuous_pi ((kf_in f (η ())).1.1 k l)) continuous_const)
          convert this using 1
          ext q
          simp only [SetLike.mem_coe, Submonoid.mem_comap, Submonoid.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
          exact sub_eq_zero.symm) (fun i => by
          obtain ⟨c, rfl⟩ := M.e'.surjective i
          rintro _ rfl
          refine Matrix.map_injective ij ?_
          simp only [MonoidHom.comp_apply, (M.gen.1 c).1, Matrix.map_mul, e, smul_mul_assoc, mul_smul_comm]
          exact congrArg _ (hz c)) · _ rfl)
      refine ⟨u⁻¹ * algebraMap _ K s, ?_⟩
      rw [← inv_smul_smul₀ u0 Z, ← e, r, scalar_apply, scalar_apply, diagonal_map (map_zero _), ← diagonal_smul]; rfl)
    (fun ξ => let ⟨u, u0, η, e⟩ := cl ξ; ⟨u, u0, fun i => (η i).map (Function.surjInv ks), e ▸ funext fun i => Matrix.ext fun k l => congrArg (algebraMap _ K) (Function.surjInv_eq ks _)⟩)
    (fun c => (D (M.z (.inr c)) * ρ (M.z (.inr c))⁻¹).map (algebraMap _ K)) ((lgL_map _ _ _ _ _).trans (by rw [l0]; exact map_zero (algebraMap _ K).mapMatrix))
  obtain ⟨s, t, t0, rfl⟩ := IsFractionRing.div_surjective (A := PS p σ) u
  obtain ⟨t, rfl⟩ := ks t
  have e3 (c) : (t • η c).map κ = s • (D (M.z (.inr c)) * ρ (M.z (.inr c))⁻¹) := Matrix.ext fun k l => ij (by
    have : φ (η c k l) = algebraMap _ K s / algebraMap _ K (κ t) * algebraMap _ K ((D (M.z (.inr c)) * ρ (M.z (.inr c))⁻¹) k l) := congrFun (congrFun (congrFun e2 c) k) l
    show φ (t * η c k l) = algebraMap _ K (s * _)
    rw [map_mul, map_mul, this, ← mul_assoc]
    exact congrArg (· * _) (mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors t0)))
  obtain ⟨E, ⟨g, v⟩, -⟩ := derivation_with_given_values p X _ n ρ' f' (Sum.elim (fun c => t • η c * ρ' (M.z (.inl c)) - ρ' (M.z (.inl c)) * t • η c) (fun c => t • η c * ρ' (M.z (.inr c))) ∘ M.e.symm)
  have v1 (c) : E (M.z (.inl c)) = t • η c * ρ' (M.z (.inl c)) - ρ' (M.z (.inl c)) * t • η c := (congrFun v (M.e _)).trans (by rw [Function.comp, M.e.symm_apply_apply]; rfl)
  have v2 (c) : E (M.z (.inr c)) = t • η c * ρ' (M.z (.inr c)) := (congrFun v (M.e _)).trans (by rw [Function.comp, M.e.symm_apply_apply]; rfl)
  refine ⟨s, E, fun a => u0 (by rw [a, map_zero, zero_div]), g, fun c => ?_, fun q k l I => ?_⟩
  · cases c with
    | none =>
      have := congrArg E rn
      rwa [g.2, derivation_map_one g, derivation_prod_eq_lgL_mul ρ' E g.2 _ (t • η) v1, (isLinearMap_lgL _ _ _).2 t η, e1, smul_zero, zero_mul, mul_zero, add_zero, ((Group.isUnit _).map ρ').mul_left_eq_zero] at this
    | some c =>
      have := congrArg E (rl c)
      rwa [g.2, g.2, v1, v2, mul_assoc, ← map_mul, rl, map_mul, sub_mul, mul_assoc, mul_assoc, sub_add_cancel, add_eq_left, ((Group.isUnit _).map ρ').mul_right_eq_zero] at this
  · have := (derivation_with_given_values p X σ n ρ f ((s • D) ∘ X.z)).unique (y₁ := s • D) (y₂ := fun q => (E q).map κ) ⟨⟨(evM X σ n (continuousFunctionSubmodule X)).smul_mem s d.1, fun x y => by simp [d.2]⟩, rfl⟩
      ⟨⟨fun k l I => g.1 k l _, fun x y => by beta_reduce; rw [g.2, Matrix.map_add _ (map_add κ), Matrix.map_mul, Matrix.map_mul, zr, zr]⟩, funext fun i => by
        obtain ⟨c | c, rfl⟩ := M.e.surjective i
        · show (E (M.z (.inl c))).map κ = s • D (M.z (.inl c))
          rw [v1, Matrix.map_sub _ (map_sub κ), Matrix.map_mul, Matrix.map_mul, e3, zr, dx, smul_sub, smul_mul_assoc, mul_smul_comm]
        · show (E (M.z (.inr c))).map κ = s • D (M.z (.inr c))
          rw [v2, Matrix.map_mul, e3, zr, smul_mul_assoc, mul_assoc, (iv ρ _).2, mul_one]⟩
    rw [this]
    exact co _ I
end ProPGrothendieck.SurfaceGroupOuterActions.K
