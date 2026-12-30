import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Patching.KuriharaVanishing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Points.WideTori
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Specialisation
namespace ArtinSoluble.L.Rep.Patch
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ B ι : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ]
  [CommRing B] [CA.IsCNL B] [PComplete p B] [IsDomain B] [Fintype ι] [DecidableEq ι] {S : Lev D.K} {g : ι → D.GK} {v : Place p}

def Gen (𝔮 : Ideal (𝔸 D.B Λ S)) (v : Place p) : Prop := ∃ g : D.GK, ↑g ∈ v.I ∧ ∀ P : Λ[X], P.coeff 0 = 1 → at' D.B S g P ∉ 𝔮

variable (S g v) in
def Sep : Prop := ∃ h : D.GK, ↑h ∈ v.I ∧ ∃ a : Torus D.K.toSubgroup S.S →ₜ* Multiplicative ℤ_[p],
  a (toTorus _ _ h) ≠ 1 ∧ ∀ i, a (toTorus _ _ (g i)) = 1

theorem sep_of_tame {σ : Type} {t : σ → 𝔾 p} (h : AreTame S t) (o : σ) (ho : t o ∈ v.I) (e : ∀ i, ∃ j ≠ o, t j = g i) : Sep S g v := by
  obtain ⟨a, -, h1, h2⟩ := h o
  have ne : a (cl _ _ (t o)) ≠ 1 := by simp [h1]
  have m : t o ∈ D.K.toSubgroup := by_contra fun n => ne (by rw [cl, dif_neg n, map_one])
  refine ⟨⟨_, m⟩, ho, Torus.lift a, by rwa [Torus.lift_toTorus, ← cl_coe], fun i => ?_⟩
  obtain ⟨j, hj, e⟩ := e i
  rw [Torus.lift_toTorus, ← cl_coe, ← e, h2 j hj]

theorem Sep.smul (h : Sep S g v) (k : D.GK) : Sep S g ((k : 𝔾 p) • v) := by
  obtain ⟨h, hh, a, h1, h2⟩ := h
  exact ⟨k * h * k⁻¹, by simpa [Place.mem_I_smul, mul_assoc] using hh, a, by simpa using h1, h2⟩

theorem thru_le {I : Ideal (𝔸 D.B Λ S)} : thru Λ S (.range g) ≤ I ↔ ∀ i, (univ D.B Λ S (g i)).1 - 1 ∈ I :=
  Ideal.span_le.trans (Set.image_subset_iff.trans Set.range_subset_iff)

variable (hg : AreTame S fun i => (g i : 𝔾 p))
include hg

variable (B) in
theorem exists_generic : ∃ (k : Type) (_ : Field k) (x : 𝔸 D.B B S →+* k), RingHom.ker x = thru B S (.range g) ∧
    Function.Injective (x.comp (algebraMap B _)) ∧ (∀ i, x (univ D.B B S (g i)) = 1) ∧ ∀ v, Sep S g v → Gen (RingHom.ker x) v := by
  obtain ⟨pr, cm⟩ := hg.isPrime (Λ := B)
  obtain ⟨k, _, x, hx⟩ := (fun {R : Type} [CommRing R] (I : Ideal R) (_ : I.IsPrime) =>
    (⟨I.ResidueField, _, _, I.ker_algebraMap_residueField⟩ : ∃ (k : Type) (_ : Field k) (x : R →+* k), RingHom.ker x = I)) _ pr
  refine ⟨k, _, x, hx, (injective_iff_map_eq_zero _).2 fun a ha => ?_, fun i => ?_, fun v ⟨h, hh, a, h1, h2⟩ => ⟨h, hh, fun P hP m => ?_⟩⟩
  · have := cm.le (x := algebraMap _ _ a) (by rw [Ideal.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hx.le ha)
    simpa using (Iwasawa.augIdeal_le (I := RingHom.ker (Iwasawa.aug B _))).2 (by simp) this
  · rw [← sub_eq_zero, ← x.map_one, ← x.map_sub]; exact thru_le.1 hx.ge i
  have := cm.le (x := aeval (Iwasawa.of B (toTorus _ _ h)) P) (by rw [Ideal.mem_comap, ← aeval_algebraMap_apply]; exact hx.le m)
  replace this := (Iwasawa.augIdeal_le (I := RingHom.ker (Iwasawa.push B a))).2 (by simp [h2]) this
  rw [RingHom.mem_ker, ← aeval_algHom_apply, Iwasawa.push_of] at this
  exact Iwasawa.isPrimitive_aeval (p := p) (not_isOfFinOrder_of_isMulTorsionFree h1) (P := P)
    (fun h0 => by simpa [hP] using congrArg (coeff · 0) h0) (by simp [this])

theorem exists_values (b : Λ →+* B) [IsLocalHom b] (β : ι → B) (hβ : ∀ i, β i - 1 ∈ maximalIdeal B) (𝔓 : Ideal B) [𝔓.IsPrime] :
    ∃ (k : Type) (_ : Field k) (s : B →+* k) (x : 𝔸 D.B Λ S →+* k), Function.Injective s ∧ (∀ a, x (algebraMap Λ _ a) = s (b a)) ∧
      (∀ i, s (β i) * x (univ D.B Λ S (g i)) = 1) ∧ (∀ v, Sep S g v → Gen (RingHom.ker x) v) ∧
      ∃ 𝔮 ≥ RingHom.ker x, 𝔮.IsPrime ∧ 𝔮.comap (algebraMap Λ _) = 𝔓.comap b := by
  obtain ⟨F, η, Fa, Fu, hη⟩ : ∃ (F : 𝔸 D.B Λ S →+* 𝔸 D.B B S) (η : D.GK → B), (∀ a, F (algebraMap Λ _ a) = algebraMap B _ (b a)) ∧
      (∀ h, F (univ D.B Λ S h) = algebraMap B _ (η h) * (univ D.B B S h).1) ∧ ∀ i, β i * η (g i) = 1 := by
    obtain ⟨χ, -, h1, h2⟩ := (free hg).exists_char _ (PComplete.mem_maximalIdeal p B) β hβ
    refine ⟨((S.edge D.B).twist χ⁻¹ fun g => by simpa using h1 g⁻¹).comp (Fix.push D.B S S le_rfl subset_rfl b),
      fun h => (χ⁻¹ (toTorus _ _ h)).1, fun a => ?_, fun h => ?_, fun i => by simp [← h2]⟩
    · rw [RingHom.comp_apply, Fix.push_algebraMap, IsScalarTower.algebraMap_apply B (Iwasawa B (Torus D.K.toSubgroup S.S)) (𝔸 D.B B S),
        Edge.twist_algebraMap, AlgEquiv.commutes]
    · rw [RingHom.comp_apply, Fix.push_univ, IsScalarTower.algebraMap_apply B (Iwasawa B (Torus D.K.toSubgroup S.S)) (𝔸 D.B B S)]
      exact (Edge.twist_algebraMap _ _ _ (Iwasawa.of B (toTorus _ _ h))).trans (by rw [Iwasawa.twist_of, RingHom.map_mul]; rfl)
  obtain ⟨k, _, x, hx, inj, one, gen⟩ := exists_generic B hg
  refine ⟨k, _, _, x.comp F, inj, fun a => congrArg x (Fa a), fun i => ?_, fun v hv => ?_, ?_⟩
  · rw [x.comp_apply F, Fu, x.map_mul, one, mul_one, ← x.comp_apply, ← map_mul, hη, map_one]
  · refine (gen v hv).imp fun h H => ⟨H.1, fun P hP m => H.2 ((P.map b).comp (C (η h) * X)) (by simp [hP]) ?_⟩
    rw [RingHom.mem_ker, apply_at] at m ⊢
    rw [← m, eval₂_comp, eval₂_map, x.comp_apply F, Fu, x.map_mul, eval₂_mul, eval₂_C, eval₂_X]
    congr 1; exact RingHom.ext fun a => congrArg x (Fa a).symm
  obtain ⟨C, _, _, _, _, _, π, _, i, -, hi, e⟩ := Edge.exists_image p (Ideal.Quotient.mk 𝔓)
  have : CA.IsCNL C := {}
  have := hi.isDomain
  obtain ⟨k', _, y, hy, inj, one, -⟩ := exists_generic C hg
  refine ⟨RingHom.ker ((y.comp (Fix.push D.B S S le_rfl subset_rfl π)).comp F), fun a ha => ?_, RingHom.ker_isPrime _, Ideal.ext fun a => ?_⟩
  · refine (thru_le (I := RingHom.ker (y.comp (Fix.push D.B S S le_rfl subset_rfl π)))).2 (fun i => ?_) (hx.le ha)
    rw [RingHom.mem_ker, RingHom.map_sub, RingHom.map_one, sub_eq_zero, RingHom.comp_apply, Fix.push_univ]; exact one i
  rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, Fa, RingHom.comp_apply, Fix.push_algebraMap, ← y.comp_apply,
    map_eq_zero_iff _ inj, ← map_eq_zero_iff _ hi, ← i.comp_apply, ← e]
  exact Ideal.Quotient.eq_zero_iff_mem

open TensorProduct in
theorem exists_point {k₀ : Type} [Field k₀] (j : Λ →+* k₀) (hj : Function.Injective j) (α : ι → k₀) (ε : ι → Λ)
    (hα : ∀ i, ε i ^ 2 = 1 ∧ ∃ (P : Λ[X]) (n : ℕ), P.Monic ∧ P.eval₂ j (α i) = 0 ∧ P.map (residue Λ) = (X - C (residue Λ (ε i))) ^ n)
    (𝔓 : Ideal Λ) [𝔓.IsPrime] :
    ∃ (k : Type) (_ : Field k) (s : k₀ →+* k) (x : 𝔸 D.B Λ S →+* k), (∀ a, x (algebraMap Λ _ a) = s (j a)) ∧
      (∀ i, s (α i * j (ε i)) * x (univ D.B Λ S (g i)) = 1) ∧ (∀ v, Sep S g v → Gen (RingHom.ker x) v) ∧
      ∃ 𝔮 ≥ RingHom.ker x, 𝔮.IsPrime ∧ 𝔮.comap (algebraMap Λ _) = 𝔓 := by
  choose hε P n hm hr hP using hα
  let _ := j.toAlgebra
  obtain ⟨B, _, _, _, t, β, ht, hb, hβ⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra Λ B) (_ : Module.Finite Λ B) (t : B →+* k₀) (β : ι → B),
      Function.Injective t ∧ t.comp (algebraMap Λ B) = j ∧ ∀ i, t (β i) = α i :=
    ⟨Algebra.adjoin Λ (.range α), _, inferInstance, Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _)
      (Set.forall_mem_range.2 fun i => ⟨P i, hm i, hr i⟩), algebraMap _ _, fun i => ⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩,
      Subtype.val_injective, rfl, fun _ => rfl⟩
  have := ht.isDomain
  have : FaithfulSMul Λ B := (faithfulSMul_iff_algebraMap_injective _ _).2 (.of_comp (f := t) (by rwa [← hb] at hj))
  have := CA.isCNL_of_finite_of_isDomain (algebraMap Λ B) (RingHom.finite_algebraMap.mpr ‹_›)
  have : IsLocalHom (algebraMap Λ B) := inferInstance
  have : PComplete p B := .of_mem (maximalIdeal B) (by simpa using map_nonunit (algebraMap Λ B) _ (PComplete.mem_maximalIdeal p Λ))
  obtain ⟨𝔓', _, ⟨lie⟩⟩ := 𝔓.nonempty_primesOver (S := B)
  obtain ⟨k, _, s, x, hs, xa, xu, gen, hq⟩ := exists_values hg (algebraMap Λ B) (fun i => β i * algebraMap Λ B (ε i)) (fun i => by
    have h1 : eval₂ (algebraMap Λ B) (β i) (P i) = 0 := ht (by rw [hom_eval₂, hb, hβ, hr, map_zero])
    have h2 := congrArg (residue B) h1
    rw [hom_eval₂, ← ResidueField.map_comp_residue, ← eval₂_map, hP, eval₂_pow, map_zero] at h2
    rw [← (algebraMap Λ B).map_one, ← hε i, sq, map_mul, ← sub_mul]
    refine Ideal.mul_mem_right _ _ ?_
    rw [← residue_eq_zero_iff, map_sub]
    simpa using eq_zero_of_pow_eq_zero h2) 𝔓'
  obtain ⟨L, _, f, f', e⟩ : ∃ (L : Type) (_ : Field L) (f : k₀ →+* L) (f' : k →+* L), ∀ a, f' (s a) = f (t a) := by
    let _ := t.toAlgebra
    let _ := s.toAlgebra
    have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain B k₀ k ht hs
    obtain ⟨M, _⟩ := Ideal.exists_maximal (k₀ ⊗[B] k)
    exact ⟨_, Ideal.Quotient.field M, (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeLeftRingHom,
      (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeRight.toRingHom,
      fun a => congrArg (Ideal.Quotient.mk M) (Algebra.TensorProduct.includeRight.commutes a)⟩
  refine ⟨L, _, f, f'.comp x, fun a => ?_, fun i => ?_, ?_⟩
  · rw [RingHom.comp_apply, xa, e, ← hb]; rfl
  · rw [← f'.map_one, ← xu i, f'.map_mul, e, t.map_mul, hβ, ← hb]; rfl
  rw [RingHom.ker_comp_of_injective _ f'.injective, lie]
  exact ⟨gen, hq⟩

end ArtinSoluble.L.Rep.Patch
