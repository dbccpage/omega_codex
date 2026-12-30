import Gln.ArtinConjecture.SolubleLayers.GaussianForms.IntegralGauge
namespace ArtinSoluble.Lin
open Matrix MvPolynomial
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {ι ι' m n m' n' : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n'] {r : m → ι} {s : n → ι} {F : Matrix m n K → K}

def IsGaussian (r : m → ι) (s : n → ι) (F : Matrix m n K → K) : Prop :=
  ∃ (c : K) (A : Matrix m m K) (B : Matrix n m K), ∀ w, Blk r s w → F w = c * (A + w * B).det

theorem exists_det_add_mul_recenter {c : K} {A : Matrix m m K} {B : Matrix n m K} {u : Matrix m n K} (h : c * (A + u * B).det ≠ 0) :
    ∃ G : Matrix n m K, ∀ w, c * (A + (u + w) * B).det = c * (A + u * B).det * (1 + w * G).det :=
  ⟨B * (A + u * B)⁻¹, fun w => by
    rw [mul_right_comm, mul_assoc, ← det_mul, add_mul (1 : Matrix m m K), one_mul, Matrix.mul_assoc,
      nonsing_inv_mul_cancel_right _ _ (right_ne_zero_of_mul h).isUnit, Matrix.add_mul, add_assoc]⟩

theorem isGaussian_iff : IsGaussian r s F ↔
    ∀ u, Blk r s u → F u ≠ 0 → ∃ G : Matrix n m K, ∀ w, Blk r s w → F (u + w) = F u * (1 + w * G).det := by
  constructor
  · rintro ⟨c, A, B, h⟩ u b e
    obtain ⟨G, hG⟩ := exists_det_add_mul_recenter (h u b ▸ e)
    exact ⟨G, fun w b' => by rw [h _ (b.add b'), h u b, hG]⟩
  · intro h
    by_cases! e : ∀ u, Blk r s u → F u = 0
    · exact ⟨0, 0, 0, by simpa using e⟩
    obtain ⟨u, b, e⟩ := e
    obtain ⟨G, hG⟩ := h u b e
    refine ⟨F u, 1 - u * G, G, fun w b' => ?_⟩
    have := hG _ (b'.sub b)
    rw [add_sub_cancel, Matrix.sub_mul] at this
    rw [this]; congr 2; abel

theorem IsGaussian.mul {r' : m' → ι'} {s' : n' → ι'} {F' : Matrix m' n' K → K} (h : IsGaussian r s F) (h' : IsGaussian r' s' F') :
    IsGaussian (Sum.map r r') (Sum.map s s') fun w => F w.toBlocks₁₁ * F' w.toBlocks₂₂ := by
  obtain ⟨c, A, B, h⟩ := h; obtain ⟨c', A', B', h'⟩ := h'
  refine ⟨c * c', fromBlocks A 0 0 A', fromBlocks B 0 0 B', fun w b => ?_⟩
  have z : w.toBlocks₁₂ = 0 := by ext i j; exact b _ _ (by simp)
  conv_rhs => rw [← fromBlocks_toBlocks w]
  simp [h w.toBlocks₁₁ fun i j e => b _ _ (by simpa), h' w.toBlocks₂₂ fun i j e => b _ _ (by simpa), z, fromBlocks_multiply, fromBlocks_add]
  ring

theorem IsGaussian.restrict {r' : m' → ι'} {s' : n' → ι'} (h : IsGaussian r s F) {u} (hu : Blk r s u) (P : Matrix m m' K) (Q : Matrix n' n K)
    (hb : ∀ w : Matrix m' n' K, Blk r' s' w → Blk r s (P * w * Q)) : IsGaussian r' s' fun w : Matrix m' n' K => F (u + P * w * Q) := by
  rw [isGaussian_iff] at h ⊢
  intro x b e
  obtain ⟨G, hG⟩ := h _ (hu.add (hb x b)) e
  refine ⟨Q * G * P, fun w b' => ?_⟩
  rw [Matrix.mul_add, Matrix.add_mul, ← add_assoc, hG _ (hb w b')]
  simp only [Matrix.mul_assoc]; rw [det_one_add_mul_comm]; simp only [Matrix.mul_assoc]

theorem map_det_add {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix m m R) (w : Matrix m n R) (B : Matrix n m R) :
    f (A + w * B).det = (A.map f + w.map f * B.map f).det := by
  rw [f.map_det, map_add]; simp

theorem lemma6 [IsAlgClosed K] [Fintype ι]
    (h : ∀ P : MvPolynomial {w : Matrix m n K // Blk r s w} K,
      (∀ F', IsGaussian r s F' → eval (fun w => F' w.1) P = 0) → eval (fun w => F w.1) P = 0) : IsGaussian r s F := by
  refine isGaussian_iff.2 fun u bu eu => ?_
  obtain ⟨E, _, k, c, A, B, gen⟩ : ∃ (E : Type) (_ : Field E) (k : K →+* E) (c : E) (A : Matrix m m E) (B : Matrix n m E),
      ∀ P : MvPolynomial {w : Matrix m n K // Blk r s w} K,
        eval₂Hom k (fun w => c * (A + w.1.map k * B).det) P = 0 → eval (fun w => F w.1) P = 0 := by
    let R := MvPolynomial (Option (m × m ⊕ n × m)) K
    let A : Matrix m m R := of fun i j => X (some (.inl (i, j)))
    let B : Matrix n m R := of fun i j => X (some (.inr (i, j)))
    have nat : ∀ {S : Type} [CommRing S] (f : R →+* S) (P : MvPolynomial {w : Matrix m n K // Blk r s w} K),
        f (eval₂Hom C (fun w => X none * (A + w.1.map (C : K →+* R) * B).det) P) =
          eval₂Hom (f.comp C) (fun w => f (X none) * (A.map f + w.1.map (f.comp C) * B.map f).det) P := fun f P => by
      rw [map_eval₂Hom]; simp only [map_mul, map_det_add]; rfl
    let f := algebraMap R (FractionRing R)
    refine ⟨FractionRing R, inferInstance, f.comp C, f (X none), A.map f, B.map f, fun P hP => h P ?_⟩
    rintro F' ⟨c', A', B', hF⟩
    rw [← nat, IsFractionRing.to_map_eq_zero_iff] at hP
    let g : R →+* K := eval fun o => o.elim c' (Sum.elim (fun x => A' x.1 x.2) fun x => B' x.1 x.2)
    have := nat g P
    rw [hP, map_zero, show g.comp C = RingHom.id K from RingHom.ext eval_C, show g (X none) = c' from eval_X _,
      show A.map g = A' from Matrix.ext fun _ _ => eval_X _, show B.map g = B' from Matrix.ext fun _ _ => eval_X _] at this
    rw [this]; simp only [fun w : {w : Matrix m n K // Blk r s w} => hF w.1 w.2]; rfl
  have := RingHom.ker_isPrime (eval fun w : {w : Matrix m n K // Blk r s w} => F w.1)
  obtain ⟨O, g, hg, un⟩ := exists_center _ (RingHom.ker (eval fun w : {w : Matrix m n K // Blk r s w} => F w.1)) gen
  have gC : ∀ x, (g (C x) : E) = k x := by simp [hg]
  have gX : ∀ w b, (g (X ⟨w, b⟩) : E) = c * (A + w.map k * B).det := by simp [hg]
  have vu := (O.valuation_eq_one_iff _).1 ((un (X ⟨u, bu⟩)).2 (by simpa))
  obtain ⟨G, hG⟩ := exists_det_add_mul_recenter (c := c) (A := A) (B := B) (u := u.map k) fun z => by rw [gX, z] at vu; simp at vu
  have hG : ∀ w (b : Blk r s w), (g (X ⟨_, bu.add b⟩) : E) = g (X ⟨u, bu⟩) * (1 + w.map k * G).det := fun w b => by
    rw [gX, gX, Matrix.map_add _ (map_add k), hG]
  obtain ⟨d, d0, hd⟩ := exists_gauge O.valuation (τ := k) (fun x => gC x ▸ O.valuation_le_one _)
    (fun x y e => by beta_reduce; rw [← map_sub, ← gC]; exact (O.valuation_eq_one_iff _).1 ((un _).2 (by simpa [sub_eq_zero])))
    k.range (fun x => ⟨x, rfl⟩) r s G (fun w b hw => by
      obtain ⟨w, rfl⟩ : ∃ w' : Matrix m n K, w'.map k = w := by choose w' e using hw; exact ⟨of w', Matrix.ext e⟩
      have := congrArg O.valuation (hG w fun i j e => by simpa using b i j e)
      rw [map_mul, vu, one_mul] at this
      exact this ▸ O.valuation_le_one _)
  let G' : Matrix n m O := of fun a b => ⟨_, O.mem_of_valuation_le_one _ (hd a b)⟩
  have hG' : ∀ w (b : Blk r s w), g (X ⟨_, bu.add b⟩) = g (X ⟨u, bu⟩) * (1 + w.map (g.comp C) * G').det := fun w b => by
    refine Subtype.ext ((hG w b).trans (congrArg (_ * ·) (Eq.trans ?_ (map_det_add O.subtype _ _ _).symm)))
    have : (w.map (g.comp C)).map O.subtype * G'.map O.subtype = diagonal (d ∘ r) * (w.map k * G * diagonal (d ∘ r)⁻¹) := by
      ext i j
      rw [diagonal_mul, mul_diagonal, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases e : r i = s a
      · simp [G', gC, e]; ring
      · simp [b i a e]
    rw [this, Matrix.map_one _ (map_zero _) (map_one _), det_one_add_mul_comm (diagonal _), Matrix.mul_assoc]; simp [d0]
  let ρ := IsLocalRing.residue O
  have red : ∀ w b, ρ (g (X ⟨w, b⟩)) = ρ (g (C (F w))) := fun w b => by
    rw [← sub_eq_zero, ← map_sub, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact fun h => (un _).1 h (by simp)
  let e : MvPolynomial (n × m) K →+* O := eval₂Hom (g.comp C) fun x => G' x.1 x.2
  obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top (ρ.comp e))
  obtain ⟨x, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 hM
  let Y : Matrix n m (MvPolynomial (n × m) K) := of fun a b => X (a, b)
  refine ⟨Y.map (eval x), fun w b => ?_⟩
  have : eval x (C (F (u + w)) - C (F u) * (1 + w.map (C (σ := n × m)) * Y).det) = 0 := by
    refine (mem_vanishingIdeal_singleton_iff x _).1 (le ?_)
    have eC : ∀ x, e (C x) = g (C x) := eval₂Hom_C _ _
    rw [RingHom.mem_ker, RingHom.comp_apply, map_sub, map_mul, map_det_add, eC, eC, map_sub, ← red _ (bu.add b), hG' w b, map_mul, map_mul, red,
      sub_eq_zero, Matrix.map_one _ (map_zero _) (map_one _), show Y.map e = G' from Matrix.ext fun _ _ => eval₂Hom_X' _ _ _,
      show (w.map C).map e = w.map (g.comp C) from Matrix.ext fun _ _ => eC _]
  rw [map_sub, map_mul, map_det_add, sub_eq_zero] at this
  simpa [Function.comp_def] using this

end ArtinSoluble.Lin
