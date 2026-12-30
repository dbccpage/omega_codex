import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.AbsolutelyIrreducible

namespace ArtinSoluble.R.Extend

open Matrix IsLocalRing Polynomial

variable {G n A κ : Type} [Group G] [Fintype n] [DecidableEq n] [CommRing A] [Field κ] (π : A →+* κ) [IsLocalHom π]

theorem eq_one_of_pow [CharZero κ] {u : A} (hu : π u = 1) {m : ℕ} (hm : m ≠ 0) (h : u ^ m = 1) : u = 1 := by
  have h1 := geom_sum_mul u m
  rw [h, sub_self] at h1
  exact sub_eq_zero.1 ((IsUnit.of_map π _ (by simpa [hu] using hm)).mul_right_eq_zero.1 h1)

theorem exists_root [CharZero κ] [IsLocalRing A] [IsArtinianRing A] {a : A} (ha : π a = 1) {m : ℕ} (hm : m ≠ 0) :
    ∃ u, π u = 1 ∧ u ^ m = a := by
  have mem (x : A) : x ∈ maximalIdeal A ↔ π x = 0 := by rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff π, isUnit_iff_ne_zero, not_not]
  obtain ⟨u, h1, h2⟩ := HenselianRing.is_henselian (I := maximalIdeal A) (X ^ m - C a) (monic_X_pow_sub_C a hm) 1
    ((mem _).2 (by simp [ha])) (.map _ (.of_map π _ (by simpa [derivative_X_pow] using hm)))
  exact ⟨u, by simpa [sub_eq_zero] using (mem _).1 h2, by simpa [sub_eq_zero] using h1⟩

theorem isUnit_of_map {P : Matrix n n A} (h : IsUnit (π.mapMatrix P)) : IsUnit P := by
  rw [isUnit_iff_isUnit_det] at h ⊢
  exact .of_map π _ (by rwa [π.map_det])

omit [IsLocalHom π] in
theorem mapMatrix_smul (a : A) (P : Matrix n n A) : π.mapMatrix (a • P) = π a • π.mapMatrix P := by ext; simp

variable {r r' : G →* Matrix n n A}

theorem eq_smul (h : (Det.of r).Irreducible) {s : G → Matrix n n A} {P Q : Matrix n n A} (hP : IsUnit P)
    (h1 : ∀ g, s g * P = P * r g) (h2 : ∀ g, s g * Q = Q * r g) : ∃ a : A, Q = a • P := by
  obtain ⟨x, rfl⟩ : P ∣ Q := hP.dvd
  obtain ⟨a, rfl⟩ := h.scalar (x := x) fun g => hP.mul_left_cancel (by rw [← mul_assoc, ← h1, mul_assoc, h2, mul_assoc])
  exact ⟨a, by simp⟩

omit [IsLocalHom π] in
theorem eq_smul' [Nonempty n] (h : (Det.of r).Irreducible) {s : G → Matrix n n A} {P Q : Matrix n n A} (hP : IsUnit P)
    (h1 : ∀ g, s g * P = P * r g) (h2 : ∀ g, s g * Q = Q * r g) (e : π.mapMatrix Q = π.mapMatrix P) :
    ∃ a : A, π a = 1 ∧ Q = a • P := by
  obtain ⟨a, rfl⟩ := eq_smul h hP h1 h2
  rw [mapMatrix_smul] at e
  exact ⟨a, smul_left_injective κ (hP.map π.mapMatrix).ne_zero (e.trans (one_smul _ _).symm), rfl⟩

variable [IsLocalRing A]

omit [IsLocalHom π] in
theorem lift (hπ : Function.Surjective π) (h : (Det.of r).Irreducible) (e : ∀ g, (r' g).trace = (r g).trace)
    {P₀ : Matrix n n κ} (h0 : ∀ g, π.mapMatrix (r' g) * P₀ = P₀ * π.mapMatrix (r g)) :
    ∃ P, π.mapMatrix P = P₀ ∧ ∀ g, r' g * P = P * r g := by
  obtain ⟨P, hP, h1⟩ := h.conj e
  have h' := h.map π
  rw [Det.map_of] at h'
  obtain ⟨a, rfl⟩ := eq_smul h' (hP.map π.mapMatrix) (fun g => by rw [← _root_.map_mul, h1, _root_.map_mul]; rfl) h0
  obtain ⟨a, rfl⟩ := hπ a
  exact ⟨a • P, mapMatrix_smul π a P, by simp [h1]⟩

variable [CharZero κ] [Nonempty n] (K : Subgroup G) [K.Normal] [K.FiniteIndex]

theorem unique (hπ : Function.Surjective π) (h : (Det.of (r.comp K.subtype)).Irreducible)
    (e : ∀ k : K, (r' k).trace = (r k).trace) {P₀ : Matrix n n κ} (hP : IsUnit P₀)
    (h0 : ∀ g, π.mapMatrix (r' g) * P₀ = P₀ * π.mapMatrix (r g)) :
    ∃ P, IsUnit P ∧ π.mapMatrix P = P₀ ∧ ∀ g, r' g * P = P * r g := by
  obtain ⟨P, rfl, h1⟩ := lift π hπ (r' := r'.comp K.subtype) h e fun k => h0 k
  have h1 (k : G) (hk : k ∈ K) : r' k * P = P * r k := h1 ⟨k, hk⟩
  have hP := isUnit_of_map π hP
  refine ⟨P, hP, rfl, fun g => ?_⟩
  obtain ⟨a, ha, h2⟩ := eq_smul' π h (s := fun k => r' (g * k * g⁻¹)) (Q := r' g * P) (hP.mul ((Group.isUnit g).map r))
    (fun k => by rw [← mul_assoc, h1 _ (‹K.Normal›.conj_mem _ k.2 g)]; simp [mul_assoc, ← _root_.map_mul])
    (fun k => by rw [← mul_assoc, ← _root_.map_mul]; simp [mul_assoc, h1]) (by simp only [_root_.map_mul, h0])
  have h3 (m : ℕ) : r' (g ^ m) * P = a ^ m • (P * r (g ^ m)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, _root_.map_mul, mul_assoc, h2, Matrix.mul_smul, ← mul_assoc, ih, _root_.map_mul, Matrix.smul_mul, smul_smul,
        mul_assoc, pow_succ']
  have h4 : a ^ K.index • (1 : Matrix n n A) = 1 := (hP.mul ((Group.isUnit (g ^ K.index)).map r)).mul_right_cancel (by
    rw [smul_one_mul, ← h3, one_mul, h1 _ (K.pow_index_mem g)])
  obtain ⟨o⟩ := ‹Nonempty n›
  rw [h2, eq_one_of_pow π ha (Subgroup.FiniteIndex.index_ne_zero (H := K)) (by simpa using congr_fun₂ h4 o o), one_smul]

theorem transfer_eq {C : Type} [CommGroup C] (φ : K →* C) (h : ∀ (g : G) k, φ (MulAut.conjNormal g k) = φ k) (g : G) :
    φ.transfer g = φ ⟨g ^ K.index, K.pow_index_mem g⟩ := by
  classical
  let Q := Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ K))
  have := Fintype.ofFinite Q
  have key (s : Finset Q) (x : Q → K) (a : Q → G) (m : Q → ℕ) (hx : ∀ q, (x q : G) = (a q)⁻¹ * g ^ m q * a q) :
      ∃ y : K, (y : G) = g ^ ∑ q ∈ s, m q ∧ ∏ q ∈ s, φ (x q) = φ y := by
    induction s using Finset.induction with
    | empty => exact ⟨1, by simp⟩
    | insert q s hq ih =>
      obtain ⟨y, h1, h2⟩ := ih
      exact ⟨MulAut.conjNormal (a q) (x q) * y, by simp [hq, hx, h1, pow_add, mul_assoc], by simp [hq, h, h2]⟩
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  obtain ⟨y, h1, h2⟩ := key .univ (fun q => ⟨_, QuotientGroup.out_conj_pow_minimalPeriod_mem K g q.out⟩) _ _ fun _ => rfl
  exact h2.trans (congrArg φ (Subtype.ext (by rw [h1, ← K.index_eq_sum_minimalPeriod g])))

theorem exists_aux [IsArtinianRing A] (hπ : Function.Surjective π) {s : K →* Matrix n n A} (h : (Det.of s).Irreducible)
    (hinv : ∀ (g : G) k, (s (MulAut.conjNormal g k)).trace = (s k).trace) (r₀ : G →* Matrix n n κ)
    (h0 : ∀ k, π.mapMatrix (s k) = r₀ k) : ∃ r : G →* Matrix n n A, (∀ g, π.mapMatrix (r g) = r₀ g) ∧ ∀ k : K, r k = s k := by
  have h1 (g : G) : ∃ P, π.mapMatrix P = r₀ g ∧ ∀ k, s (MulAut.conjNormal g k) * P = P * s k :=
    lift π hπ (r' := s.comp (MulAut.conjNormal g : MulAut K).toMonoidHom) h (hinv g) fun k => by
      rw [MonoidHom.comp_apply, h0, h0, ← _root_.map_mul, ← _root_.map_mul]
      exact congrArg r₀ (by simp)
  have hu {g P} (e : π.mapMatrix P = r₀ g) : IsUnit P := isUnit_of_map π (e ▸ (Group.isUnit g).map r₀)
  obtain ⟨V, hV⟩ : ∃ V : G →* Aˣ, ∀ g, (V g : A) = (s ⟨g ^ K.index, K.pow_index_mem g⟩).det :=
    ⟨_, fun g => congrArg Units.val (transfer_eq K (detMonoidHom.comp s).toHomUnits (fun g k => Units.ext (by
      obtain ⟨P, e, hP⟩ := h1 g
      exact ((isUnit_iff_isUnit_det _).1 (hu e)).mul_right_cancel (by simpa [mul_comm] using congrArg det (hP k)))) g)⟩
  have m0 : Fintype.card n * K.index ≠ 0 := mul_ne_zero Fintype.card_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have h2 (g : G) : ∃ P, π.mapMatrix P = r₀ g ∧ (∀ k, s (MulAut.conjNormal g k) * P = P * s k) ∧ P.det ^ K.index = V g := by
    obtain ⟨P, e, hP⟩ := h1 g
    have hd := ((isUnit_iff_isUnit_det _).1 (hu e)).pow K.index
    obtain ⟨a, ha⟩ : P.det ^ K.index ∣ V g := hd.dvd
    obtain ⟨u, u1, rfl⟩ := exists_root π (a := a) ((hd.map π).mul_left_cancel (by
      rw [← _root_.map_mul, ← ha, hV, _root_.map_pow, π.map_det, π.map_det, h0, e]; simp)) m0
    exact ⟨u • P, by rw [mapMatrix_smul, u1, one_smul, e], by simp [hP], by rw [ha, det_smul]; ring⟩
  choose P P1 P2 P3 using h2
  have uniq (g Q) (Q1 : π.mapMatrix Q = r₀ g) (Q2 : ∀ k, s (MulAut.conjNormal g k) * Q = Q * s k)
      (Q3 : Q.det ^ K.index = V g) : P g = Q := by
    obtain ⟨a, ha, rfl⟩ := eq_smul' π h (hu (P1 g)) (P2 g) Q2 (Q1.trans (P1 g).symm)
    rw [det_smul, mul_pow, P3, ← pow_mul] at Q3
    rw [eq_one_of_pow π ha m0 ((V g).isUnit.mul_right_cancel (by rw [Q3, one_mul])), one_smul]
  refine ⟨⟨⟨P, uniq _ _ (by simp) (by simp) (by simp)⟩, fun g g' => uniq _ _ (by simp only [_root_.map_mul, P1]) (fun k => ?_)
    (by simp [mul_pow, P3])⟩, P1, fun k => uniq _ _ (h0 k) (fun k' => ?_) (by rw [hV, ← det_pow, ← _root_.map_pow]; rfl)⟩
  · dsimp only
    rw [_root_.map_mul, MulAut.mul_apply, ← mul_assoc, P2, mul_assoc, P2, mul_assoc]
  · rw [← _root_.map_mul, ← _root_.map_mul]
    exact congrArg s (Subtype.ext (by simp))

theorem exists_extension [IsArtinianRing A] (hπ : Function.Surjective π) {s : K →* Matrix n n A} (h : (Det.of s).Irreducible)
    (hinv : ∀ (g : G) k, (s (MulAut.conjNormal g k)).trace = (s k).trace) (r₀ : G →* Matrix n n κ)
    (h0 : ∀ k : K, (r₀ k).trace = π (s k).trace) :
    ∃ r : G →* Matrix n n A, (∀ g, π.mapMatrix (r g) = r₀ g) ∧ Det.of (r.comp K.subtype) = .of s := by
  have h' := h.map π
  rw [Det.map_of] at h'
  obtain ⟨P, hP, e⟩ := h'.conj (r' := r₀.comp K.subtype) fun k => (h0 k).trans (AddMonoidHom.map_trace _ _)
  obtain ⟨P, rfl⟩ : ∃ Q, π.mapMatrix Q = P := ⟨P.map (Function.surjInv hπ), by ext; simp [Function.surjInv_eq]⟩
  obtain ⟨U, rfl⟩ := isUnit_of_map π hP
  let s' : K →* Matrix n n A := ⟨⟨fun k => U.1 * s k * U⁻¹.1, by simp⟩, fun _ _ => by
    simp only [_root_.map_mul, mul_assoc, Units.inv_mul_cancel_left]⟩
  have hs : Det.of s' = .of s := Det.ext (funext fun k => (Amitsur.charpolyRev_mul_comm _ _).trans (by
    rw [Units.inv_mul_cancel_left]; rfl))
  obtain ⟨r, h1, h2⟩ := exists_aux π K hπ (s := s') (hs ▸ h) (by simpa only [← Det.trace_of, hs] using hinv) r₀ fun k =>
    hP.mul_right_cancel (Eq.trans (by
      rw [← _root_.map_mul, ← _root_.map_mul]; exact congrArg _ (Units.inv_mul_cancel_right _ _) :
        _ = π.mapMatrix U.1 * π.mapMatrix (s k)) (e k).symm)
  exact ⟨r, h1, by rw [← hs]; exact congrArg _ (MonoidHom.ext h2)⟩

end ArtinSoluble.R.Extend
