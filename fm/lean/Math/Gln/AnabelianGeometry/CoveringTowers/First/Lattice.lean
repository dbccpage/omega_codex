import Gln.AnabelianGeometry.CoveringTowers.Crowell.Hopf
import Gln.AnabelianGeometry.CoveringTowers.First.Divided
import Gln.AnabelianGeometry.CoveringTowers.First.Symplectic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.First

open Matrix IsLocalRing Symplectic

variable {p g n : ℕ} [Fact p.Prime] {E : ProfiniteGrp.{0}} {T : Type} [CommGroup T] [TopologicalSpace T]
  {α : E → T →ₜ* T} {K : Crowell p T} {R : Type} [CommRing R] [IsDomain R]

structure FibreLattice (A : K.Action α) (φ : Iwasawa p T →+* R) (π : R) (H : Subgroup E) (n : ℕ) where
  hom : K.module →ₛₗ[φ] (Fin n ⊕ Fin n → R)
  rep : H →* Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R
  smul_mem : ∀ y, π • y ∈ Submodule.span R (Set.range hom)
  hom_rep : ∀ (e : H) v, hom (A.rep e v) = rep e *ᵥ hom v
  trace_rep : ∀ (e : H) (f : Module.End (Iwasawa p T) K.module) (τ : Iwasawa p T),
    (∀ v, f v = A.rep e v) → HasTrace f τ → (rep e).trace = φ τ
  eventually : ∀ c : R, (∀ᶠ a in nhds (0 : Iwasawa p T), π * c ∣ φ a) →
    ∀ᶠ e in nhds (1 : H), ∀ i j, c ∣ (rep e - 1) i j
  scalar_iff : ∀ e : H, (∃ c : R, rep e = c • 1) ↔
    ∀ (v v' : K.module) (l l' : Module.Dual (Iwasawa p T) K.module),
      φ (l (A.rep e v) * l' v' - l v * l' (A.rep e v')) = 0

theorem Divided.exists_fibreLattice {φ : Iwasawa p T →+* R} {π : R} (D : Divided K φ π (Fin n ⊕ Fin n))
    (A : K.Action α) {H : Subgroup E} (hH : ∀ e ∈ H, ∀ a, φ (Iwasawa.map p (α e) a) = φ a)
    {c : ∀ e, K.ChainMap K (α e)} (hc : ∀ e, ⇑(c e).hom = A.rep e) :
    ∃ V : FibreLattice A φ π H n, ∀ e : H, V.rep e = D.matrix (c e) := by
  have h (e : H) (v) : D.hom (A.rep e v) = D.matrix (c e) *ᵥ D.hom v := by
    rw [← hc, D.hom_hom _ (hH e e.2)]
  let r : H →* Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
    { toFun e := D.matrix (c e)
      map_one' := D.matrix_ext fun v => by rw [← h]; simp
      map_mul' e e' := D.matrix_ext fun v => by rw [← mulVec_mulVec, ← h, ← h, ← h]; simp }
  refine ⟨⟨D.hom, r, D.smul_mem, h, fun e f τ hf hτ => ?_, fun a ha => ?_, fun e => D.scalar_iff (h e)⟩,
    fun _ => rfl⟩
  · obtain ⟨c', hc'⟩ := (Crowell.isSemilinear_linearMap f).exists_chainMap
      (Crowell.isOpen_range_of_surjective Function.surjective_id)
    have hid (a) : φ (Iwasawa.map p (.id T) a) = φ a := by rw [Iwasawa.map_id, AlgHom.id_apply]
    have : r e = D.matrix c' := D.matrix_ext fun v => by rw [← D.hom_hom c' hid, hc', hf]; exact (h e v).symm
    rw [this, D.trace_matrix c' hid, ← c'.trace_eq (fun _ => rfl) (congrFun hc'), K.hasTrace_iff.1 hτ]
  · simp only [Filter.eventually_all]
    exact D.eventually_dvd (fun v => ((A.continuous v).comp continuous_subtype_val).tendsto' _ _ (by simp))
      h ha

theorem coordinates_mulVec_eq_zero {t : Fin g ⊕ Fin g → R} {w : Matrix (Fin g ⊕ Fin g) (Fin n ⊕ Fin n) R}
    (hw : IsFrame t w) {Ω : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R} {m : R}
    (h : Symplectic.transvection t 1 * Ω * (Symplectic.transvection t 1)ᵀ = m • Ω) :
    (coordinates w * Ω) *ᵥ (t ᵥ* J (Fin g) R) = 0 := by
  have hC : coordinates w * Symplectic.transvection t 1 = coordinates w := by
    simp [Symplectic.transvection, Matrix.mul_add, mul_vecMulVec, hw.coordinates_mulVec]
  have ht : t ⬝ᵥ t ᵥ* J (Fin g) R = 0 := by
    rw [dotProduct_comm, ← dotProduct_mulVec]
    exact form_self t
  replace h := congr(coordinates w * $h)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hC, Matrix.mul_smul] at h
  simp only [Symplectic.transvection, one_smul, transpose_add, transpose_one, transpose_vecMulVec,
    Matrix.mul_add, Matrix.mul_one, mul_vecMulVec] at h
  generalize coordinates w * Ω = B, t ᵥ* J (Fin g) R = y at h ht
  obtain ⟨k, hk⟩ := hw.primitive
  ext i
  by_contra hi
  obtain rfl : 1 = m := mul_right_cancel₀ hi <| by
    simpa [add_mulVec, vecMulVec_mulVec, smul_mulVec, ht] using congr(($h *ᵥ y) i)
  exact hi (by simpa [vecMulVec_apply, hk.ne_zero] using congr($h i k))

theorem exists_tangent_frame (ρ : FullRepresentation p g E)
    (b : T ≃ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p])) (A : K.Action α)
    (hα : ∀ e x, (b (α e x)).toAdd = ρ.hom e *ᵥ (b x).toAdd) {t : Fin g ⊕ Fin g → ℤ_[p]}
    {w : Matrix (Fin g ⊕ Fin g) (Fin n ⊕ Fin n) ℤ_[p]} (hw : IsFrame t w) :
    ∃ (x s : Fin K.rank → ℤ_[p]) (W : Matrix (Fin K.rank) (Fin n ⊕ Fin n) ℤ_[p])
      (C : Matrix (Fin n ⊕ Fin n) (Fin K.rank) ℤ_[p]), (∀ k, x k = form t (b (K.basis k)).toAdd) ∧
      IsUnit (s ⬝ᵥ x) ∧ C * W = 1 ∧ C *ᵥ K.form *ᵥ x = 0 ∧ x ᵥ* W = 0 ∧
      ∀ e, C * K.toMatrix K (α e) * W = coordinates w * ρ.hom e * w := by
  let B : Matrix (Fin g ⊕ Fin g) (Fin K.rank) ℤ_[p] := .of fun i k => (b (K.basis k)).toAdd i
  have hB (x : T) : B *ᵥ (K.coord x).toAdd = (b x).toAdd := by
    rw [← vecMul_transpose, vecMul_eq_sum]
    exact (K.isBasis.toAdd_map_eq_sum (b : T →ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p])) x).symm
  obtain ⟨B', hB'⟩ := (mulVec_surjective_iff_exists_right_inverse (A := B)).1 fun y =>
    ⟨_, (hB (b.symm (.ofAdd y))).trans (by simp)⟩
  have hρ (e) : B * K.toMatrix K (α e) = ρ.hom e * B :=
    Matrix.ext fun i k => congrFun ((hB _).trans (hα e (K.basis k))) i
  have hBw : B * (B' * w) = w := by rw [← Matrix.mul_assoc, hB', Matrix.one_mul]
  obtain ⟨k, hk⟩ := hw.primitive
  refine ⟨t ᵥ* J _ _ ᵥ* B, (B' * J (Fin g) ℤ_[p]) *ᵥ Pi.single k 1, B' * w, coordinates w * B,
    fun k => (dotProduct_mulVec ..).symm, ?_, ?_, ?_, ?_, fun e => ?_⟩
  · rw [dotProduct_comm, dotProduct_mulVec, vecMul_vecMul, ← Matrix.mul_assoc, hB']
    simpa [J_squared, vecMul_neg] using hk
  · rw [Matrix.mul_assoc, hBw, hw.coordinates_mul]
  · obtain ⟨e, he⟩ := ρ.full _ (transvection_mem t 1)
    obtain ⟨m, hm⟩ := (A.isSemilinear e).exists_similitude (A.base_bijective e) (A.rep.apply_bijective e)
    have : (ρ.hom e * B) * K.form * (ρ.hom e * B)ᵀ = (m : ℤ_[p]) • (B * K.form * Bᵀ) := by
      simpa [← hρ, Matrix.mul_assoc] using congr(B * $hm * Bᵀ)
    have := coordinates_mulVec_eq_zero hw (Ω := B * K.form * Bᵀ) (m := m)
      (by simpa [he, Matrix.mul_assoc] using this)
    simpa only [← mulVec_mulVec, mulVec_transpose] using this
  · rw [vecMul_vecMul, hBw]
    exact dotProduct_eq_zero _ fun v => by simpa only [form, dotProduct_mulVec] using hw.orthogonal v
  · rw [Matrix.mul_assoc _ B, hρ]
    simp only [Matrix.mul_assoc, hBw]

theorem exists_fibreLattice [IsLocalRing R] (ρ : FullRepresentation p g E)
    (b : T ≃ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p])) (A : K.Action α)
    (hα : ∀ e x, (b (α e x)).toAdd = ρ.hom e *ᵥ (b x).toAdd) (φ : Iwasawa p T →+* R) {π : R}
    (hπ : π ≠ 0) (hπ' : residue R π = 0) {t : Fin g ⊕ Fin g → ℤ_[p]}
    {w : Matrix (Fin g ⊕ Fin g) (Fin n ⊕ Fin n) ℤ_[p]} (hw : IsFrame t w)
    (hφ : ∀ x, ∃ c, φ (Iwasawa.of p x - 1) = π * c ∧
      residue R c = residue R (φ (algebraMap ℤ_[p] _ (form t (b x).toAdd))))
    (H : Subgroup E) (hH : ∀ e ∈ H, ∀ a, φ (Iwasawa.map p (α e) a) = φ a) :
    ∃ (V : FibreLattice A φ π H n) (u : E →* ℤ_[p]), ∀ (e : H) i j, residue R (V.rep e i j) =
      residue R (φ (algebraMap ℤ_[p] _ (u e * (coordinates w * ρ.hom e * w) i j))) := by
  obtain ⟨x, s, W, C, hx, hs, hCW, hC, hW, hρ⟩ := exists_tangent_frame ρ b A hα hw
  let ψ : ℤ_[p] →+* ResidueField R := (residue R).comp (φ.comp (algebraMap _ _))
  choose ξ hξ hξx using fun k => hφ (K.basis k)
  replace hξ : φ ∘ K.param = π • ξ := funext hξ
  replace hξx : residue R ∘ ξ = ψ ∘ x := funext fun k => (hξx k).trans congr(ψ $(hx k)).symm
  have hI : Iwasawa.augmentationIdeal p T ≤ RingHom.ker ((residue R).comp φ) := by
    rw [← K.span_param, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    simpa [hπ'] using congr(residue R ($hξ k))
  have hψ (P : Matrix (Fin K.rank) (Fin K.rank) (Iwasawa p T)) :
      (P.map φ).map (residue R) = (P.map (Iwasawa.augmentation p T)).map ψ :=
    Matrix.ext fun i k => (RingHom.sub_mem_ker_iff _).1 (hI (Iwasawa.sub_augmentation_mem (P i k)))
  obtain ⟨η, hη, hηx⟩ : ∃ η, φ ∘ K.relation = π • η ∧ residue R ∘ η = ψ ∘ (K.form *ᵥ x) := by
    obtain ⟨P, -, -, -, hP⟩ := K.exists_alternating
    refine ⟨P.map φ *ᵥ ξ, funext fun i => ?_, funext fun i => ?_⟩
    · rw [← hP, Function.comp_apply, RingHom.map_mulVec, hξ, mulVec_smul]
    · simp only [Function.comp_apply, RingHom.map_mulVec, hψ, hξx, K.map_augmentation_eq_form hP]
  have hne {s x : Fin K.rank → ℤ_[p]} (hs : IsUnit (s ⬝ᵥ x)) : ψ ∘ x ≠ 0 := fun h => by
    simpa [RingHom.map_dotProduct, h] using hs.map ψ
  have hs' : IsUnit (s ᵥ* K.form⁻¹ ⬝ᵥ K.form *ᵥ x) := by
    rwa [dotProduct_mulVec, vecMul_vecMul, nonsing_inv_mul _ K.isUnit_det_form, vecMul_one]
  have hcard : Fintype.card (Fin K.rank) = Fintype.card (Fin n ⊕ Fin n) + 2 := by
    rw [Fintype.card_fin, K.rank_eq_card (.of_equiv b), Fintype.card_sum, Fintype.card_sum, hw.card]
    ring
  have hξη : ξ ⬝ᵥ η = 0 := by
    simpa [RingHom.map_dotProduct, hξ, hη, hπ, dotProduct_comm ξ] using congr(φ $K.relation_dotProduct)
  obtain ⟨S, hSW, hSC⟩ := Splitting.exists_of_residue hcard hξη (hηx ▸ hne hs') (hξx ▸ hne hs)
    (W := W.map ψ) (C := C.map ψ) (by rw [← Matrix.map_mul, hCW]; simp)
    (funext fun i => by rw [hηx, ← RingHom.map_mulVec, hC]; simp)
    (funext fun i => by rw [hξx, ← RingHom.map_vecMul, hW]; simp)
  have hopen (e) := Crowell.isOpen_range_of_surjective (A.base_bijective e).2
  choose c hc using fun e => (A.isSemilinear e).exists_chainMap (hopen e)
  obtain ⟨V, hV⟩ := Divided.exists_fibreLattice ⟨η, ξ, S, hπ, hη, hξ⟩ A hH hc
  refine ⟨V, A.scalar.toMonoidHom, fun e i j => ?_⟩
  have : (V.rep e).map (residue R) =
      (Crowell.scalar (α e) (A.rep e) • (coordinates w * ρ.hom e * w)).map ψ := by
    rw [hV, Divided.matrix, Matrix.map_mul, Matrix.map_mul, hSW, hSC, hψ, ← Matrix.map_mul,
      ← Matrix.map_mul, (c e).map_augmentation_middle, Matrix.mul_smul, Matrix.smul_mul, hρ, ← hc,
      (c e).scalar_hom (hopen e)]
  exact congr($this i j)

end MainClauses.AnabelianReciprocity.Tower.First
