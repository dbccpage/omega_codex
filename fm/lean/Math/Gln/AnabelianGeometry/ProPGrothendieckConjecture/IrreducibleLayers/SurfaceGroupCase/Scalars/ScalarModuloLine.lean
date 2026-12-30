import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Trace

noncomputable section
namespace ProPGrothendieck.IR
open Matrix Module
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
theorem s1_sc {K H : Type} [Field K] [CharZero K] [AddCommGroup H] [Module K H] {r : ℕ} (B : Basis (Fin r) K H) (A A' : Fin (r ^ 2) → End K H) (τ : End K H)
    (d : (of fun i j => LinearMap.trace K H (A j * A i)).det ≠ 0) (e : ∀ i, A i * A' i = 1) (c : ∀ i j, Commute (A' i * τ * A i - τ) (A j)) : ∃ s : K, τ = s • 1 := by
  have := Module.Finite.of_basis B
  have li : LinearIndependent K A := Fintype.linearIndependent_iff.2 fun g o => congrFun (eq_zero_of_vecMul_eq_zero d (funext fun j => by
    simpa [Finset.mul_sum, vecMul, dotProduct] using congrArg (fun x => LinearMap.trace K H (A j * x)) o))
  have sp := li.span_eq_top_of_card_eq_finrank' (by simp [finrank_linearMap, finrank_eq_card_basis B, sq])
  have k : ∀ D : End K H, (∀ j, Commute D (A j)) → ∃ s : K, D = s • 1 := fun D h => by
    have : D ∈ Subalgebra.center K (End K H) := Subalgebra.mem_center_iff.2 fun x => ((Submodule.span_le (p := (Subalgebra.centralizer K {D}).toSubmodule)).2 (by
      rintro _ ⟨j, rfl⟩ _ rfl
      exact h j) (sp.ge (Submodule.mem_top (x := x))) D rfl).symm
    rw [Algebra.IsCentral.center_eq_bot, Algebra.mem_bot] at this
    obtain ⟨s, rfl⟩ := this
    exact ⟨s, Algebra.algebraMap_eq_smul_one s⟩
  refine k τ fun j => ?_
  obtain ⟨s, h⟩ := k _ (c j)
  have t := congrArg (LinearMap.trace K H) h
  rw [map_sub, LinearMap.trace_mul_comm, ← mul_assoc, e, one_mul, sub_self, map_smul, LinearMap.trace_one, finrank_eq_card_basis B, Fintype.card_fin, smul_eq_mul, eq_comm, mul_eq_zero] at t
  rw [t.resolve_right (Nat.cast_ne_zero.2 (by rintro rfl; exact j.elim0)), zero_smul, sub_eq_zero] at h
  show _ = _
  conv_rhs => rw [← h, ← mul_assoc, ← mul_assoc, e, one_mul]
variable {R S : Type} [CommRing R] [CommRing S] {h : ℕ}
def symplecticDualVector (ξ : Fin h ⊕ Fin h → R) : Fin h ⊕ Fin h → R := Sum.elim (fun i => -ξ (.inr i)) fun i => ξ (.inl i)
theorem s1_dot (ξ w : Fin h ⊕ Fin h → R) : mu ξ w = symplecticDualVector ξ ⬝ᵥ w := by
  simp only [mu, dotProduct, Fintype.sum_sum_type, symplecticDualVector, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem s1_map (φ : R →+* S) (ξ : Fin h ⊕ Fin h → R) : symplecticDualVector (φ ∘ ξ) = φ ∘ symplecticDualVector ξ := funext (by rintro (i | i) <;> simp [symplecticDualVector])
theorem s1_mu (φ : R →+* S) {ξ : Fin h ⊕ Fin h → R} {J m} (e : ∀ w, mu ξ (J *ᵥ w) = m * mu ξ w) (w) : mu (φ ∘ ξ) (J.map φ *ᵥ w) = φ m * mu (φ ∘ ξ) w := by
  have : symplecticDualVector ξ ᵥ* J = m • symplecticDualVector ξ := funext fun i => by simpa [s1_dot, dotProduct_mulVec, -mulVec_single] using e (Pi.single i 1)
  rw [s1_dot, s1_dot, dotProduct_mulVec, s1_map, ← smul_eq_mul, ← smul_dotProduct]
  congr 1
  funext i
  rw [← RingHom.map_vecMul, this]
  simp
theorem sum_smul_single_sub_single_eq_smul (f w : Fin h ⊕ Fin h → R) (o) (e : f ⬝ᵥ w = 0) : ∑ j, w j • (Pi.single j (f o) - Pi.single o (f j) : _ → R) = f o • w := by
  ext k
  rw [dotProduct_comm] at e
  by_cases n : k = o <;> simp [Pi.single_apply, mul_sub, n, mul_comm (f o), show ∑ j, w j * f j = 0 from e]
theorem s1_pi {K : Type} [Field K] (φ : R →+* K) (fi : Function.Injective φ) {Z : Type} [AddCommGroup Z] [Module R Z] (ev : Z →ₗ[R] Fin h ⊕ Fin h → R) (b : Z) (o : Fin h) (ho : ev b (.inl o) ≠ 0)
    (inj : Function.Injective ev) (rg : ∀ w, mu (ev b) w = 0 ↔ ∃ c, ev c = w) : ∃ (H : Type) (_ : AddCommGroup H) (_ : Module K H) (_ : Basis (Fin (2 * h - 2)) K H) (π : Z →+ H),
    (∀ r c, π (r • c) = φ r • π c) ∧ π b = 0 ∧ (∀ {A A' : End K H}, (∀ c, A (π c) = A' (π c)) → A = A') ∧ (∀ (J : Matrix _ _ K) m (Q : End R Z), Q b = b → (∀ c, J *ᵥ (φ ∘ ev c) = φ ∘ ev (Q c)) →
      (∀ w, mu (φ ∘ ev b) (J *ᵥ w) = m * mu (φ ∘ ev b) w) → ∃ A : End K H, (∀ c, A (π c) = π (Q c)) ∧ LinearMap.trace _ _ A = J.trace - 1 - m) ∧ (∀ Q : End R Z, Q b = b → ∃ A : End K H, ∀ c, A (π c) = π (Q c)) ∧
    ∀ c c' (s : K), π c' = s • π c → ∃ m, ∀ k, m * φ (ev b k) = φ (ev c' k) - s * φ (ev c k) := by
  let ξ := φ ∘ ev b
  obtain ⟨⟨B⟩, ka⟩ := koszulMiddleHomologyFree_holds K h ξ ⟨.inl o, ((map_ne_zero_iff φ fi).2 ho).isUnit⟩
  have mP : ∀ c, φ ∘ ev c ∈ SymplecticOrthogonal ξ := fun c => by
    rw [mem_symplecticOrthogonal_iff, s1_dot, s1_map, ← RingHom.map_dotProduct, ← s1_dot, (rg _).2 ⟨c, rfl⟩, map_zero]
  obtain ⟨π0, h0⟩ : ∃ π0 : Z →+ SymplecticOrthogonal ξ, ∀ c, (π0 c).1 = φ ∘ ev c := ⟨⟨⟨fun c => ⟨_, mP c⟩, Subtype.ext (funext fun i => by simp)⟩, fun x y => Subtype.ext (funext fun i => by simp)⟩, fun _ => rfl⟩
  obtain ⟨π, hπ⟩ : ∃ π : Z →+ OrthogonalModSpan ξ, ∀ c, π c = Submodule.mkQ _ (π0 c) := ⟨(Submodule.mkQ _).toAddMonoidHom.comp π0, fun _ => rfl⟩
  have πs : ∀ r c, π (r • c) = φ r • π c := fun r c => by rw [hπ, hπ, ← map_smul]; exact congrArg _ (Subtype.ext (funext fun i => by simp [h0]))
  have πb : π b = 0 := (hπ b).trans ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton.2 ⟨1, (one_smul _ _).trans (h0 b).symm⟩))
  choose z hz using fun j => (rg (Pi.single j (symplecticDualVector (ev b) (.inr o)) - Pi.single (.inr o) (symplecticDualVector (ev b) j))).1 (by simp [s1_dot, mul_comm])
  have f0 : φ (symplecticDualVector (ev b) (.inr o)) ≠ 0 := (map_ne_zero_iff φ fi).2 ho
  have ex : ∀ {A A' : End K (OrthogonalModSpan ξ)}, (∀ c, A (π c) = A' (π c)) → A = A' := fun {A A'} e => LinearMap.ext fun w => by
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ w
    have : φ (symplecticDualVector (ev b) (.inr o)) • (Submodule.mkQ _ w : OrthogonalModSpan ξ) = ∑ j, w.1 j • π (z j) := by
      simp only [hπ, ← map_smul, ← map_sum]
      refine congrArg _ (Subtype.ext ?_)
      refine (sum_smul_single_sub_single_eq_smul _ _ (.inr o) ((s1_dot _ _).symm.trans ((mem_symplecticOrthogonal_iff _ _).1 w.2))).symm.trans ?_
      rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun j _ => congrArg (w.1 j • ·) (funext fun i => by rw [h0]; simp [hz, ξ, s1_map, Pi.single_apply, apply_ite φ])
    refine smul_right_injective _ f0 ?_
    beta_reduce
    rw [← map_smul A, ← map_smul A', this, map_sum, map_sum]
    simp only [map_smul, e]
  have kj : ∀ (J : Matrix _ _ K) m (Q : End R Z), Q b = b → (∀ c, J *ᵥ (φ ∘ ev c) = φ ∘ ev (Q c)) → (∀ w, mu ξ (J *ᵥ w) = m * mu ξ w) →
      ∃ A : End K (OrthogonalModSpan ξ), (∀ c, A (π c) = π (Q c)) ∧ LinearMap.trace _ _ A = J.trace - 1 - m := fun J m Q q1 q2 q3 => by
    obtain ⟨A, a1, a2, -⟩ := ka J m (by rw [q2, q1]) q3
    exact ⟨A, fun c => let ⟨w, w1, w2⟩ := a1 (π0 c); by rw [hπ, hπ, show π0 (Q c) = w from Subtype.ext (by rw [w1, h0, h0, q2])]; exact w2, a2⟩
  have kq : ∀ Q : End R Z, Q b = b → ∃ A : End K (OrthogonalModSpan ξ), ∀ c, A (π c) = π (Q c) := fun Q q => by
    have e : ∀ w, (of fun k j => φ (ev ((Q - 1) (z j)) k)) *ᵥ w = ∑ j, w j • φ ∘ ev ((Q - 1) (z j)) := fun w => funext fun k => by simp [mulVec, dotProduct, mul_comm]
    refine (kj (1 + (φ (symplecticDualVector (ev b) (.inr o)))⁻¹ • of fun k j => φ (ev ((Q - 1) (z j)) k)) 1 Q q (fun c => ?_) fun w => ?_).imp fun _ a => a.1
    · have := inj (a₁ := ∑ j, ev c j • z j) (a₂ := symplecticDualVector (ev b) (.inr o) • c) (by simp only [map_sum, map_smul, hz]; exact sum_smul_single_sub_single_eq_smul _ _ _ ((s1_dot _ _).symm.trans ((rg _).2 ⟨c, rfl⟩)))
      rw [add_mulVec, one_mulVec, smul_mulVec, e, ← eq_sub_iff_add_eq', inv_smul_eq_iff₀ f0]
      funext k
      simpa [mul_sub] using congrArg (fun x => φ (ev ((Q - 1) x) k)) this
    · rw [add_mulVec, one_mulVec, smul_mulVec, e, ← koszulMap_eq_mu, map_add, map_smul, map_sum, Finset.sum_eq_zero fun j _ => by rw [map_smul, koszulMap_eq_mu, (mem_symplecticOrthogonal_iff _ _).1 (mP _), smul_zero], smul_zero, add_zero, one_mul, koszulMap_eq_mu]
  exact ⟨_, _, _, B, π, πs, πb, ex, kj, kq, fun c c' s e => by
    rw [hπ, hπ, ← map_smul] at e
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ] at e
    obtain ⟨m, w⟩ := Submodule.mem_span_singleton.1 (Submodule.mem_comap.1 e)
    exact ⟨m, fun k => by simpa [h0, ξ] using congrFun w k⟩⟩
theorem s1_core (K : Type) [Field K] [CharZero K] [Algebra R K] [IsDomain R] [IsFractionRing R K] {Z : Type} [AddCommGroup Z] [Module R Z] (ev : Z →ₗ[R] Fin h ⊕ Fin h → R) (b : Z) (o : Fin h) (ho : ev b (.inl o) ≠ 0) (inj : Function.Injective ev)
    (rg : ∀ w, mu (ev b) w = 0 ↔ ∃ c, ev c = w) (τ : End R Z) (P P' : Fin ((2 * h - 2) ^ 2) → End R Z) (t : Matrix _ _ R) (tb : τ b = 0) (pb : ∀ i, P i b = b ∧ P' i b = b ∧ P i * P' i = 1)
    (d : t.det ≠ 0) (tj : ∀ i j, ∃ J m, (∀ c, J *ᵥ ev c = ev (P j (P i c))) ∧ (∀ w, mu (ev b) (J *ᵥ w) = m * mu (ev b) w) ∧ t i j = J.trace - 1 - m)
    (cm : ∀ i j c, ∃ s m : R, s ≠ 0 ∧ s • (τ (P j c) - P j (τ c) - (P' i (τ (P i (P j c))) - P j (P' i (τ (P i c))))) = m • b) (c : Z) :
    ∃ s l m : R, s ≠ 0 ∧ s • τ c = l • c + m • b := by
  let φ := algebraMap R K
  have fi : Function.Injective φ := IsFractionRing.injective R K
  obtain ⟨H, _, _, B, π, πs, πb, ex, kj, kq, fin⟩ := s1_pi φ fi ev b o ho inj rg
  choose A hA using fun i => kq _ (pb i).1
  choose A' hA' using fun i => kq _ (pb i).2.1
  obtain ⟨T, hT⟩ := kq (τ + 1) (by simp [tb])
  replace hT : ∀ c, (T - 1) (π c) = π (τ c) := fun c => by simp [hT]
  obtain ⟨s, e⟩ := s1_sc B A A' (T - 1) (by
    convert (map_ne_zero_iff φ fi).2 d
    rw [RingHom.map_det]
    congr 1
    ext i j
    obtain ⟨J, m, j1, j2, j3⟩ := tj i j
    obtain ⟨C, c1, c2⟩ := kj (J.map φ) (φ m) (P j * P i) (by simp [pb]) (fun c => funext fun k => by rw [← RingHom.map_mulVec, j1]; rfl) (s1_mu φ j2)
    rw [of_apply, show A j * A i = C from ex fun c => by simp [hA, c1], c2]
    simp [j3, AddMonoidHom.map_trace]) (fun i => ex fun c => by rw [End.mul_apply, hA', hA, ← End.mul_apply, (pb i).2.2]; rfl) fun i j => ex fun c => by
      obtain ⟨s, m, s0, e⟩ := cm i j c
      have := congrArg π e
      rw [πs, πs, πb, smul_zero, smul_eq_zero_iff_right ((map_ne_zero_iff φ fi).2 s0)] at this
      generalize T - 1 = T at hT
      simp only [End.mul_apply, LinearMap.sub_apply, map_sub, hA, hA', hT] at this ⊢
      linear_combination (norm := abel) -this
  have := hT c
  rw [e, eq_comm] at this
  obtain ⟨m, w⟩ := fin _ _ _ this
  obtain ⟨s1, s2, s3, rfl⟩ := IsFractionRing.div_surjective (A := R) s
  obtain ⟨m1, m2, m3, rfl⟩ := IsFractionRing.div_surjective (A := R) m
  replace s3 := nonZeroDivisors.ne_zero s3
  replace m3 := nonZeroDivisors.ne_zero m3
  refine ⟨s2 * m2, s1 * m2, m1 * s2, mul_ne_zero s3 m3, inj (funext fun k => fi ?_)⟩
  have u : φ m1 / φ m2 * φ (ev b k) = φ (ev (τ c) k) - φ s1 / φ s2 * φ (ev c k) := w k
  have := (map_ne_zero_iff φ fi).2 s3
  have := (map_ne_zero_iff φ fi).2 m3
  field_simp at u
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  linear_combination -u
end ProPGrothendieck.IR
