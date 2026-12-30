import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rescaling.DerivationsAndGradients

open MvPolynomial Matrix Filter
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.L
variable {F σ A : Type} [Field F] [CharZero F] [Fintype σ] [Fintype A] {r : ℕ}

theorem exists_relation_of_smoothAt {S : Set (MP σ F)} (hI : Irr S) {x₀} (h0 : x₀ ∈ Zs S) (hs : Smt S r x₀) (u : Fin (r + 2) → σ) :
    ∃ Q : MP (Fin (r + 2)) F, Q ≠ 0 ∧ rename u Q ∈ ZeroLocusVanishingIdeal S := by
  classical
  haveI := zeroLocusVanishingIdeal_isPrime hI
  obtain ⟨K, _, _, ξ, hξ⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (ξ : σ → K), ∀ f, aeval ξ f = 0 ↔ f ∈ ZeroLocusVanishingIdeal S :=
    ⟨(ZeroLocusVanishingIdeal S).ResidueField, _, _, _, fun f => by
      rw [← aeval_unique (IsScalarTower.toAlgHom F (MP σ F) (ZeroLocusVanishingIdeal S).ResidueField)]; exact Ideal.algebraMap_residueField_eq_zero⟩
  by_contra! k
  have ai : AlgebraicIndependent F (ξ ∘ u) := algebraicIndependent_iff.2 fun Q e => by_contra fun h =>
    k Q h ((hξ _).1 ((aeval_rename _ _ _).trans e))
  choose D hD using fun i : Fin (r + 2) => exists_der ai fun j => (1 : Matrix _ _ K) j i
  obtain ⟨κ, f, -, h1, h2⟩ := exists_linearIndependent' F fun f : S => gd x₀ f
  haveI := h2.finite
  haveI := Fintype.ofFinite κ
  obtain ⟨w, hw⟩ := ind_dual (W := ⊥) fun c e => _root_.funext (Fintype.linearIndependent_iff.1 h2 c e)
  let G : Matrix κ σ (MP σ F) := of fun i a => pderiv a (f i).1
  let w' : Matrix σ κ (MP σ F) := of fun a j => C (w j a)
  let B : Matrix σ (Fin (r + 2)) K := of fun a i => D i (ξ a)
  have e1 : (G * w').map (eval x₀) = 1 := by
    ext i j
    simpa [G, w', Matrix.mul_apply, gd, dotProduct] using (hw j).2 i
  have e2 : IsUnit (G.map (aeval ξ) * w'.map (aeval ξ)) := by
    rw [← Matrix.map_mul, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro e
    have := (hξ _).1 ((AlgHom.map_det (aeval ξ) _).trans e) x₀ h0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, e1, det_one] at this
    exact one_ne_zero this
  have e3 : G.map (aeval ξ) * B = 0 := by
    ext i j
    refine (der_aeval (D j) ξ (f i).1).symm.trans ?_
    rw [(hξ _).2 fun x hx => hx.2 _ (f i).2, map_zero]; rfl
  have e4 : (of fun j a => if u j = a then (1 : K) else 0) * B = 1 := by
    ext i j
    simpa [B, Matrix.mul_apply] using hD j i
  have r1 := rank_add_rank_le_card_of_mul_eq_zero e3
  have r2 := (rank_of_isUnit _ e2).ge.trans (rank_mul_le_left _ _)
  have r3 := rank_mul_le_right (of fun j a => if u j = a then (1 : K) else 0) B
  have r4 : Module.finrank F (Submodule.span F (gd x₀ '' S)) + r + 1 = Fintype.card σ := hs
  rw [Set.image_eq_range, ← h1, finrank_span_eq_card h2] at r4
  rw [e4, rank_one, Fintype.card_fin] at r3
  omega

def ts (t : Fin r → MP σ F) (m : A → MP σ F) (s : Fin r × A → F) (i : Fin r) : MP σ F := t i + ∑ α, C (s (i, α)) * m α

omit [CharZero F] [Fintype σ] in
theorem gradient_linearFamily (t : Fin r → MP σ F) (m : A → MP σ F) (s i x) : gd x (ts t m s i) = gd x (t i) + ∑ α, s (i, α) • gd x (m α) := by
  funext a
  simp [gd, ts, Finset.sum_apply]

theorem core {t : Fin r → MP σ F} {m : A → MP σ F} (U : Ultrafilter (Fin r × A → F)) (hU : ∀ h : MP (Fin r × A) F, h ≠ 0 → ∀ᶠ s in U, eval s h ≠ 0)
    (x : (Fin r × A → F) → σ → F) (α : A) (h1 : ∀ᶠ s in U, ∀ i, eval (x s) (ts t m s i) = 0) (h2 : ∀ᶠ s in U, eval (x s) (m α) ≠ 0) :
    (∃ v : Fin r → (Fin r × A → F) → σ → F, (∀ f, (∀ᶠ s in U, eval (x s) f = 0) → ∀ i, ∀ᶠ s in U, gd (x s) f ⬝ᵥ v i s = 0) ∧
      ∀ᶠ s in U, (of fun j i => gd (x s) (ts t m s j) ⬝ᵥ v i s).det ≠ 0) ∧
    ∃ u : Fin r → σ, ∀ Q, (∀ᶠ s in U, eval (x s ∘ u) Q = 0) → Q = 0 := by
  classical
  obtain ⟨K, _, _, π, hs, hz⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (π : ((Fin r × A → F) → F) →ₐ[F] K), Function.Surjective π ∧
      ∀ f, π f = 0 ↔ ∀ᶠ s in U, f s = 0 := by
    letI : Algebra F (Germ (U : Filter (Fin r × A → F)) F) := ((Germ.coeRingHom _).comp (algebraMap F _)).toAlgebra
    exact ⟨Germ (U : Filter (Fin r × A → F)) F, _, _, ⟨Germ.coeRingHom _, fun _ => rfl⟩, fun g => Germ.inductionOn g fun f => ⟨f, rfl⟩,
      fun f => Germ.coe_eq (g := 0)⟩
  have hπ : ∀ {ι : Type} (y : (Fin r × A → F) → ι → F) Q, aeval (fun a => π fun s => y s a) Q = π fun s => eval (y s) Q := fun y Q => by
    rw [← comp_aeval_apply]
    exact congrArg π (_root_.funext fun s => comp_aeval_apply _ (Pi.evalAlgHom F (fun _ => F) s) Q)
  have ai : AlgebraicIndependent F fun a => π fun s => s a := algebraicIndependent_iff.2 fun Q e => by_contra fun h =>
    ((hU Q h).and ((hz _).1 ((hπ id Q).symm.trans e))).exists.elim fun s k => k.1 k.2
  choose D hD using fun i => exists_der ai (Pi.single (i, α) 1)
  choose v hv using fun i a => hs (D i (π fun s => x s a))
  have dot : ∀ i (g : (Fin r × A → F) → σ → F), (π fun s => g s ⬝ᵥ fun a => v i a s) = ∑ a, (π fun s => g s a) * D i (π fun s => x s a) := by
    intro i g
    simp only [← hv, ← map_mul, ← map_sum]
    exact congrArg π (_root_.funext fun s => by rw [Finset.sum_apply]; rfl)
  have ch : ∀ i f, D i (π fun s => eval (x s) f) = π fun s => gd (x s) f ⬝ᵥ fun a => v i a s := fun i f => by
    rw [← hπ, der_aeval, dot]
    simp only [hπ]; rfl
  have k : ∀ i j, (π fun s => gd (x s) (ts t m s j) ⬝ᵥ fun a => v i a s) = -(π fun s => eval (x s) (m α)) * if j = i then 1 else 0 := by
    intro i j
    have e1 : (fun s => eval (x s) (ts t m s j)) = (fun s => eval (x s) (t j)) + ∑ β, (fun s => s (j, β)) * fun s => eval (x s) (m β) := by
      funext s; simp [ts, Finset.sum_apply]
    have e2 : (fun s => gd (x s) (ts t m s j) ⬝ᵥ fun a => v i a s) = (fun s => gd (x s) (t j) ⬝ᵥ fun a => v i a s) +
        ∑ β, (fun s => s (j, β)) * fun s => gd (x s) (m β) ⬝ᵥ fun a => v i a s := by
      funext s; simp [gradient_linearFamily, Finset.sum_apply, sum_dotProduct]
    have e3 := congrArg (D i) ((hz _).2 (h1.mono fun s k => k j))
    rw [e1] at e3
    rw [e2]
    simp only [map_add, map_sum, map_mul, Derivation.leibniz, ch, hD, smul_eq_mul, map_zero, Finset.sum_add_distrib] at e3 ⊢
    rw [Finset.sum_eq_single (f := fun β => _ * Pi.single (M := fun _ => K) (i, α) 1 (j, β)) α
      (fun β _ hb => by simp [hb]) (by simp)] at e3
    simp only [Pi.single_apply, Prod.mk.injEq, and_true] at e3
    linear_combination e3
  refine ⟨⟨fun i s a => v i a s, fun f hf i => (hz _).1 (by rw [← ch, (hz _).2 hf, map_zero]), ?_⟩, ?_⟩
  · have : ∀ i j, ∀ᶠ s in U, (gd (x s) (ts t m s j) ⬝ᵥ fun a => v i a s) + eval (x s) (m α) * (if j = i then 1 else 0) = 0 := fun i j =>
      (hz ((fun s => gd (x s) (ts t m s j) ⬝ᵥ fun a => v i a s) + (fun s => eval (x s) (m α)) * algebraMap F _ (if j = i then 1 else 0))).1
        (by rw [map_add, map_mul, k, π.commutes]; split_ifs <;> simp)
    filter_upwards [h2, eventually_all.2 fun i => eventually_all.2 (this i)] with s a b
    have : (of fun j i => gd (x s) (ts t m s j) ⬝ᵥ fun a => v i a s) = (-eval (x s) (m α)) • (1 : Matrix (Fin r) (Fin r) F) := by
      ext j i
      rw [Matrix.smul_apply, one_apply, smul_eq_mul, neg_mul]
      exact eq_neg_of_add_eq_zero_left (b i j)
    rw [this, det_smul, det_one, mul_one]
    exact pow_ne_zero _ (neg_ne_zero.2 a)
  · have m0 : -(π fun s => eval (x s) (m α)) ≠ 0 := neg_ne_zero.2 fun e => (h2.and ((hz _).1 e)).exists.elim fun s k => k.1 k.2
    obtain ⟨u, hu⟩ := jac_rank (x := fun a => π fun s => x s a) D (by
      rw [Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun K (Fin r))]
      intro j
      refine (Submodule.smul_mem_iff _ m0).1 ((Submodule.mem_span_range_iff_exists_fun K).2
        ⟨fun a => π fun s => gd (x s) (ts t m s j) a, _root_.funext fun i => ?_⟩)
      rw [Finset.sum_apply]
      refine ((dot i _).symm.trans (k i j)).trans ?_
      simp [Pi.single_apply, eq_comm])
    exact ⟨u, fun Q e => algebraicIndependent_iff.1 hu Q ((hπ (fun s => x s ∘ u) Q).trans ((hz _).2 e))⟩

end MumfordTateTateForms.LG.LevelRing.L
