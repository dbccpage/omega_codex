import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Characters

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries
open scoped Matrix
theorem k2_kl (kl : StableSubspacesSplitAlongLines) {B E I : Type} [CommRing B] [IsDomain B] [Fintype I] [DecidableEq I] (R : Subring B) (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] (𝓔 : Filter E) (g : E → B ≃+* B) (ε : E → I → B) (S : Set (I → B)) (i : I)
    (hS : ∀ w ∈ S, ∀ j, w j ∈ R) (st : ∀ᶠ e in 𝓔, ((∀ f, g e f ∈ R ↔ f ∈ R) ∧ ∀ j, ε e j ∈ R ∧ ε e j ≠ 0) ∧ ∀ w ∈ S, ∃ c ∈ R, c ≠ 0 ∧ ∃ w' ∈ S, ∀ j, w' j = c * ε e j * g e (w j))
    (ind : ∀ j ≠ i, ∀ f ∈ R, ∀ h ∈ R, f ≠ 0 → h ≠ 0 → ¬ ∀ᶠ e in 𝓔, ε e i * g e f * h = ε e j * f * g e h) :
    ∀ w ∈ S, ∃ c : B, c ≠ 0 ∧ Pi.single i (c * w i) ∈ Submodule.span B S := by
  intro w hw
  let a := algebraMap R K
  have ia : Function.Injective a := IsFractionRing.injective R K
  let E' := {e // (∀ f, g e f ∈ R ↔ f ∈ R) ∧ ∀ j, ε e j ∈ R ∧ ε e j ≠ 0}
  let g' : E' → R ≃+* R := fun e => ⟨(g e.1).toEquiv.subtypeEquiv fun f => (e.2.1 f).symm, fun x y => Subtype.ext (map_mul (g e.1) x.1 y.1), fun x y => Subtype.ext (map_add (g e.1) x.1 y.1)⟩
  let σ : E' → K ≃+* K := fun e => IsFractionRing.ringEquivOfRingEquiv (g' e)
  have hσ : ∀ e x, σ e (a x) = a (g' e x) := fun e x => IsFractionRing.ringEquivOfRingEquiv_algebraMap _ x
  have n0 : ∀ x : R, x.1 ≠ 0 → a x ≠ 0 := fun x o => (map_ne_zero_iff a ia).2 fun q => o (congrArg Subtype.val q)
  let u : E' → I → Kˣ := fun e j => .mk0 (a ⟨_, (e.2.2 j).1⟩) (n0 _ (e.2.2 j).2)
  let t : S → I → K := fun w j => a ⟨_, hS _ w.2 j⟩
  have k := kl K E' I (comap Subtype.val 𝓔) σ u (Submodule.span K (Set.range t)) {i} ?_ ?_ (t ⟨w, hw⟩) (Submodule.subset_span ⟨_, rfl⟩)
  · have cl : ∀ v ∈ Submodule.span K (Set.range t), ∃ c : R, c ≠ 0 ∧ ∃ y : I → R, (fun j => (y j).1) ∈ Submodule.span B S ∧ ∀ j, a (y j) = a c * v j := fun v o => by
      induction o using Submodule.span_induction with
      | mem x o =>
        obtain ⟨x, rfl⟩ := o
        exact ⟨1, one_ne_zero, fun j => ⟨_, hS _ x.2 j⟩, Submodule.subset_span x.2, fun j => by simp [t]⟩
      | zero => exact ⟨1, one_ne_zero, 0, zero_mem _, by simp⟩
      | add x y _ _ h h' =>
        obtain ⟨c, n, z, m, e⟩ := h
        obtain ⟨c', n', z', m', e'⟩ := h'
        exact ⟨c * c', mul_ne_zero n n', c' • z + c • z', add_mem (Submodule.smul_mem _ c'.1 m) (Submodule.smul_mem _ c.1 m'), fun j => by simp [e, e']; ring⟩
      | smul b x _ h =>
        obtain ⟨c, n, z, m, e⟩ := h
        obtain ⟨f, h, o, rfl⟩ := IsFractionRing.div_surjective (A := R) b
        have : a h ≠ 0 := (map_ne_zero_iff a ia).2 (nonZeroDivisors.ne_zero o)
        exact ⟨c * h, mul_ne_zero n (nonZeroDivisors.ne_zero o), f • z, Submodule.smul_mem _ f.1 m, fun j => by
          simp only [Pi.smul_apply, smul_eq_mul, map_mul, e]; change _ = _ * a h * (a f / a h * _); field_simp⟩
    obtain ⟨c, n, y, m, e⟩ := cl _ k
    refine ⟨c, fun q => n (Subtype.ext q), ?_⟩
    convert m using 1
    funext j
    have q := e j
    by_cases o : j = i
    · subst o
      rw [if_pos (Set.mem_singleton _), ← map_mul] at q
      rw [ia q, Pi.single_eq_same]; rfl
    · rw [if_neg (show j ∉ ({i} : Set I) from o), mul_zero, map_eq_zero_iff a ia] at q
      rw [q, Pi.single_eq_of_ne o]; rfl
  · refine (st.comap Subtype.val).mono fun e h v o => ?_
    induction o using Submodule.span_induction with
    | mem x o =>
      obtain ⟨x, rfl⟩ := o
      obtain ⟨c, m, n, y, o, q⟩ := h.2 _ x.2
      convert Submodule.smul_mem _ (a ⟨c, m⟩)⁻¹ (Submodule.subset_span (Set.mem_range_self (⟨y, o⟩ : S))) using 1
      funext j
      rw [Pi.smul_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (n0 _ n), hσ, Units.val_mk0, ← map_mul, ← map_mul]
      exact congrArg a (Subtype.ext ((mul_assoc _ _ _).symm.trans (q j).symm))
    | zero => convert Submodule.zero_mem _ using 1; funext j; simp
    | add x y _ _ h h' => convert add_mem h h' using 1; funext j; simp [mul_add]
    | smul b x _ h => convert Submodule.smul_mem _ (σ e b) h using 1; funext j; simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring
  · rintro _ rfl j o b h
    obtain ⟨f, d, m, rfl⟩ := IsFractionRing.div_surjective (A := R) b
    by_contra n
    have d0 := nonZeroDivisors.ne_zero m
    refine ind j o f f.2 d d.2 (fun q => n (by rw [show f = 0 from Subtype.ext q]; simp)) (fun q => d0 (Subtype.ext q)) ((st.and (eventually_comap.1 h)).mono fun e q => ?_)
    have z := q.2 ⟨e, q.1.1⟩ rfl
    rw [map_div₀, hσ, hσ, ← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff ((map_ne_zero_iff a ia).2 ((map_ne_zero_iff _ (g' _).injective).2 d0)) ((map_ne_zero_iff a ia).2 d0),
      Units.val_mk0, Units.val_mk0, ← map_mul, ← map_mul, ← map_mul, ← map_mul] at z
    exact congrArg Subtype.val (ia z)
theorem exists_single_mem_span (kl : StableSubspacesSplitAlongLines) {B E I : Type} [CommRing B] [IsDomain B] [Fintype I] [DecidableEq I] (R : Subring B) (𝓔 : Filter E) (g : E → B ≃+* B) (ε : E → Matrix I I B) (S : Set (Matrix I I B)) (i j : I)
    (hS : ∀ w ∈ S, ∀ x y, w x y ∈ R) (st : ∀ᶠ e in 𝓔, ((∀ f, g e f ∈ R ↔ f ∈ R) ∧ ∀ x y, ε e x y ∈ R ∧ ε e x y ≠ 0) ∧ ∀ w ∈ S, ∃ c ∈ R, c ≠ 0 ∧ ∃ w' ∈ S, ∀ x y, w' x y = c * ε e x y * g e (w x y))
    (ind : ∀ x y, ∀ f ∈ R, ∀ h ∈ R, f ≠ 0 → h ≠ 0 → (∀ᶠ e in 𝓔, ε e i j * g e f * h = ε e x y * f * g e h) → i = x ∧ j = y) :
    ∀ w ∈ S, ∃ c : B, c ≠ 0 ∧ Matrix.single i j (c * w i j) ∈ Submodule.span B S := by
  intro b hb
  let T : Matrix I I B ≃ₗ[B] (I × I → B) := ⟨⟨⟨fun a x => a x.1 x.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun a => .of fun x y => a (x, y), fun _ => rfl, fun _ => rfl⟩
  obtain ⟨c, c0, k⟩ := k2_kl kl R (FractionRing R) 𝓔 g (fun e x => ε e x.1 x.2) (T '' S) (i, j) (by rintro _ ⟨a, o, rfl⟩ x; exact hS a o _ _)
    (st.mono fun e h => ⟨⟨h.1.1, fun x => h.1.2 _ _⟩, by
      rintro _ ⟨a, o, rfl⟩
      obtain ⟨c, m, n, w, u, q⟩ := h.2 a o
      exact ⟨c, m, n, _, ⟨w, u, rfl⟩, fun x => q _ _⟩⟩)
    (fun x o f m h m' f0 h0 q => o (Prod.ext_iff.2 (ind x.1 x.2 f m h m' f0 h0 q) : (i, j) = x).symm) _ ⟨b, hb, rfl⟩
  refine ⟨c, c0, ?_⟩
  have k' := (Submodule.mem_map_equiv _).1 ((Submodule.map_span T.toLinearMap S).symm ▸ k)
  convert k' using 1
  ext1 x y
  show _ = Pi.single (M := fun _ => B) (i, j) (c * b i j) (x, y)
  simp [Matrix.single, Pi.single_apply, eq_comm]
theorem conj_adjugate_map_entry {B L I : Type} [CommRing B] [CommRing L] [Fintype I] [DecidableEq I] (γ : L →+* B) (g : B →+* B) (P : Matrix I I B) (a v : Matrix I I L) (f : L → L) (c : B) (ε ε' : I → B)
    (h : ∀ φ, γ (f φ) = g (γ φ)) (u : ∀ i, ε i * ε' i = 1) (q : ∀ i k, (P * a.map γ) i k = c * ε i * g (P i k)) (x y : I) :
    (P * (a * v.map f * a.adjugate).map γ * P.adjugate) x y = (c * c ^ (Fintype.card I - 1) * ∏ k, ε k) * (ε x * ε' y) * g ((P * v.map γ * P.adjugate) x y) := by
  have q' : P * a.map γ = c • (Matrix.diagonal ε * P.map g) := by ext1 x y; simp [q, mul_assoc]
  have e1 : P * (a * v.map f * a.adjugate).map γ * P.adjugate = (P * a.map γ) * (v.map γ).map g * (P * a.map γ).adjugate := by
    rw [Matrix.map_mul, Matrix.map_mul, show a.adjugate.map γ = (a.map γ).adjugate from γ.map_adjugate a, Matrix.adjugate_mul_distrib, show (v.map f).map γ = (v.map γ).map g from Matrix.ext fun _ _ => h _]
    simp only [Matrix.mul_assoc]
  have e2 : (P * v.map γ * P.adjugate).map g = P.map g * (v.map γ).map g * (P.map g).adjugate := by
    rw [Matrix.map_mul, Matrix.map_mul]; exact congrArg _ (g.map_adjugate P)
  show _ = _ * (P * v.map γ * P.adjugate).map g x y
  rw [e1, e2, q', Matrix.adjugate_smul, Matrix.adjugate_mul_distrib, Matrix.adjugate_diagonal, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_assoc (Matrix.diagonal _),
    Matrix.mul_assoc (Matrix.diagonal _), Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ y), smul_eq_mul, smul_eq_mul]
  generalize (P.map g * (v.map γ).map g * (P.map g).adjugate) x y = z
  linear_combination (-c * c ^ (Fintype.card I - 1) * ε x * z * ∏ k ∈ Finset.univ.erase y, ε k) * u y
theorem k2_le (kl : StableSubspacesSplitAlongLines) {C : Type} [Field C] {r : ℕ} (K : DichotomyData C r) (R : Subring C⟦X⟧) (g : K.E → C⟦X⟧ ≃+* C⟦X⟧) (ε ε' : K.E → Fin r → C⟦X⟧) ζ (γ : K.Λ →ₐ[C] C⟦X⟧) (P : Matrix (Fin r) (Fin r) C⟦X⟧) z
    (a0 : (∀ f, coeff 0 (γ f) = K.ev ζ f) ∧ ∀ i j, coeff 0 (P i j) = K.y ζ (z i) j) (d : P.det ≠ 0) (hγ : ∀ f, γ f ∈ R) (hP : ∀ i j, P i j ∈ R) (hε : ∀ e i, ε e i ∈ R ∧ ε' e i ∈ R ∧ ε e i * ε' e i = 1)
    (st : ∀ᶠ e in K.𝓔, (∀ f, g e f ∈ R ↔ f ∈ R) ∧ (∀ φ : K.Λ, ∃ φ' : K.Λ, K.σ e (algebraMap _ _ φ) = algebraMap _ _ φ' ∧ γ φ' = g e (γ φ)) ∧
      ∃ (a : Matrix (Fin r) (Fin r) K.Λ), ∃ c ∈ R, c ≠ 0 ∧ (K.m e).1 = a.map (algebraMap _ _) ∧ ∀ i k, (P * a.map γ) i k = c * ε e i * g e (P i k))
    (ind : ∀ i j i' j', ∀ f ∈ R, ∀ h ∈ R, f ≠ 0 → h ≠ 0 → (∀ᶠ e in K.𝓔, ε e i * ε' e j * g e f * h = ε e i' * ε' e j' * f * g e h) → i = j ∧ i' = j' ∨ i = i' ∧ j = j') : K.IsLineWithRows ζ γ P z := by
  have n : ∀ e i, ε e i ≠ 0 ∧ ε' e i ≠ 0 := fun e i => ⟨left_ne_zero_of_mul_eq_one (hε e i).2.2, right_ne_zero_of_mul_eq_one (hε e i).2.2⟩
  refine ⟨a0, d, ?_, ?_⟩
  · rintro M hM _ rfl w hw i
    refine k2_kl kl R (FractionRing R) K.𝓔 g ε _ i ?_ ((st.and hM).mono ?_) (fun j o f m h m' f0 h0 q => ?_) w hw
    · rintro _ ⟨v, -, rfl⟩ j
      exact sum_mem (t := Finset.univ) fun k _ => mul_mem (hP j k) (hγ (v k))
    · rintro e ⟨⟨s, t, a, c, m, c0, u, q⟩, o⟩
      refine ⟨⟨s, fun j => ⟨(hε e j).1, (n e j).1⟩⟩, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      choose f h h' using t
      refine ⟨c, m, c0, _, ⟨a *ᵥ (f ∘ v), ?_, rfl⟩, fun j => ?_⟩
      · convert o _ hv using 1
        funext j
        simp [u, Matrix.mulVec, dotProduct, h]
      · rw [show γ ∘ (a *ᵥ (f ∘ v)) = a.map γ *ᵥ (γ ∘ f ∘ v) from funext fun j => by simp [Matrix.mulVec, dotProduct], Matrix.mulVec_mulVec]
        simp [Matrix.mulVec, dotProduct, q, h', Finset.mul_sum, mul_assoc]
    · exact o ((ind i j j j f m h m' f0 h0 (q.mono fun e y => by linear_combination ε' e j * y)).elim (·.1) (·.1)).symm
  · rintro A hA _ rfl b hb i j ij
    refine exists_single_mem_span kl R K.𝓔 g (fun e => .of fun x y => ε e x * ε' e y) _ i j ?_ ((st.and hA).mono ?_)
      (fun x y f m h m' f0 h0 q => (ind i j x y f m h m' f0 h0 q).resolve_left fun y => ij y.1) b hb
    · rintro _ ⟨a, -, rfl⟩ x y
      let P' : Matrix (Fin r) (Fin r) R := fun i j => ⟨_, hP i j⟩
      simp only [Matrix.mul_apply]
      refine sum_mem fun k _ => mul_mem (sum_mem fun k _ => mul_mem (hP _ _) (hγ _)) ?_
      rw [show P.adjugate = _ from (R.subtype.map_adjugate P').symm]
      exact (P'.adjugate k y).2
    · rintro e ⟨⟨s, t, a, c, m, c0, u, q⟩, o⟩
      refine ⟨⟨s, fun x y => ⟨mul_mem (hε e _).1 (hε e _).2.1, mul_ne_zero (n e _).1 (n e _).2⟩⟩, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      choose f h h' using t
      refine ⟨c * c ^ (Fintype.card (Fin r) - 1) * ∏ k, ε e k, mul_mem (mul_mem m (pow_mem m _)) (prod_mem fun k _ => (hε e k).1),
        mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ c0)) (Finset.prod_ne_zero_iff.2 fun k _ => (n e k).1), _, ⟨a * v.map f * a.adjugate, ?_, rfl⟩,
        conj_adjugate_map_entry γ.toRingHom (g e).toRingHom P a v f c (ε e) (ε' e) h' (fun i => (hε e i).2.2) q⟩
      convert A.smul_mem (K.m e).1.det (o _ hv) using 1
      rw [Matrix.map_mul, Matrix.map_mul, show a.adjugate.map _ = _ from (algebraMap K.Λ K.F).map_adjugate a, RingHom.mapMatrix_apply, ← u, ← Matrix.mul_smul]
      congr 1
      · congr 1; ext x y; exact (h _).symm
      · rw [← Matrix.one_mul (K.m e)⁻¹.1, ← Matrix.smul_mul, ← Matrix.adjugate_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
end ProPGrothendieck.HyperbolicCurves
