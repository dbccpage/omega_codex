import Gln.AnabelianGeometry.CoveringTowers.Algebra.Factorial
import Gln.AnabelianGeometry.CoveringTowers.Algebra.Reflexive
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.GoldmanLocal

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic

open Module Function TensorProduct

namespace Goldman

variable {S O M : Type} [CommRing S] [Ring O] [Algebra S O] [Module.Finite S O] [AddCommGroup M]
  [Module S M] {tr : O →ₗ[S] S} {n : ℕ}

theorem bijective [CharZero S] [Free S O] [NeZero n] (hc : ∀ a b, tr (a * b) = tr (b * a))
    (h : 1 ∈ goldmanIdeal tr) (hn : tr 1 = n) (ρ : O →ₐ[S] Matrix (Fin n) (Fin n) S) :
    Bijective ρ := by
  have rank : finrank S O = n * n := by
    have := trace_mulLeftRight hc h 1 1
    rw [show LinearMap.mulLeftRight S ((1 : O), (1 : O)) = .id by ext; simp, LinearMap.trace_id, hn] at this
    exact_mod_cast this
  obtain ⟨ι, _, z, z', hz⟩ := h
  let L : Matrix (Fin n) (Fin n) S →ₗ[S] O := ∑ i, (Matrix.entryLinearMap S S 0 0 ∘ₗ
    ∑ j, LinearMap.mulLeftRight S (ρ (z j * z' i), ρ (z' j))).smulRight (z i)
  have inv : LeftInverse L ρ := fun w => by
    simp only [L, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
      LinearMap.mulLeftRight_apply, ← map_mul, ← map_sum, mul_assoc _ _ w, (hz _).1]
    simpa using (hz w).2
  let e : Matrix (Fin n) (Fin n) S ≃ₗ[S] O := .ofFinrankEq _ _ (by simp [finrank_matrix, rank])
  exact ⟨inv.injective, (inv.rightInverse_of_injective
    (OrzechProperty.injective_of_surjective_of_injective e.toLinearMap L e.injective
      inv.surjective)).surjective⟩

variable [IsDomain S] [IsRegularLocalRing S] [Module.Finite S M]

theorem nonempty_algEquiv [CharZero S] [NeZero (finrank S M)] (hc : ∀ a b, tr (a * b) = tr (b * a))
    (h : 1 ∈ goldmanIdeal tr) (hn : tr 1 = finrank S M) (ρ : O →ₐ[S] End S M) :
    Nonempty (O ≃ₐ[S] Matrix (Fin (finrank S M)) (Fin (finrank S M)) S) := by
  have : Nontrivial O := ⟨1, 0, fun e => NeZero.ne (finrank S M : S) (by rw [← hn, e, map_zero])⟩
  have := projective h
  have : Free S O := free_of_flat_of_isLocalRing
  let : Module O M := .compHom M ρ.toRingHom
  have : IsScalarTower S O M := ⟨fun a w v => LinearMap.congr_fun (map_smul ρ a w) v⟩
  obtain ⟨P, _, _, _, _, _, _, hP⟩ := hasFreeModule hc h M
  exact ⟨.ofBijective _ (bijective hc h hn
    ((LinearMap.toMatrixAlgEquiv (finBasisOfFinrankEq S P hP)).toAlgHom.comp (Algebra.lsmul S S P)))⟩

variable [IsReflexive S M]

theorem free_of_matrix [NeZero n] (hn : finrank S M = n) (ρ : Matrix (Fin n) (Fin n) S →ₐ[S] End S M) :
    Free S M := by
  have := RegularLocal.uniqueFactorizationMonoid S
  let E (i j : Fin n) := ρ (Matrix.single i j 1)
  have mul (i j k l : Fin n) (v : M) : E i j (E k l v) = if j = k then E i l v else 0 := by
    rw [← End.mul_apply, ← map_mul]
    split_ifs with e <;> simp [e, E]
  let N := LinearMap.ker (E 0 0 - 1)
  have mem (v : M) : v ∈ N ↔ E 0 0 v = v := sub_eq_zero
  have : IsReflexive S N := ReflexiveModule.ker _
  let e : M ≃ₗ[S] Fin n → N := .ofLinearMap
    (LinearMap.pi fun i => (E 0 i).codRestrict N fun v => by simp [mem, mul])
    (∑ i, E i 0 ∘ₗ N.subtype ∘ₗ LinearMap.proj i)
    (LinearMap.ext fun v => funext fun i => Subtype.ext (by simpa [mul] using (mem _).1 (v i).2))
    (LinearMap.ext fun v => by
      simpa [mul] using show (∑ i, E i i) v = v by rw [← map_sum, Matrix.sum_single_one, map_one]; rfl)
  have rank (k : ℕ) : finrank S (Fin k → N) = k * finrank S N := by
    let K := FractionRing S
    rw [← (isBaseChange S (Fin k → N) K).finrank_eq, ← (isBaseChange S N K).finrank_eq,
      (piRight S K K fun _ : Fin k => N).finrank_eq, finrank_pi_fintype]
    simp
  obtain ⟨f⟩ := ReflexiveModule.nonempty_linearEquiv_of_finrank_eq_one (R := S) (M := N)
    ((Nat.mul_eq_left (NeZero.ne n)).1 (by rw [← rank, ← e.finrank_eq, hn]))
  have := Free.of_equiv f.symm
  exact .of_equiv e.symm

theorem free [CharZero S] (hc : ∀ a b, tr (a * b) = tr (b * a)) (h : 1 ∈ goldmanIdeal tr)
    (hn : tr 1 = finrank S M) (ρ : O →ₐ[S] End S M) : Free S M := by
  obtain _ | _ := subsingleton_or_nontrivial M
  · infer_instance
  have : NeZero (finrank S M) := ⟨finrank_pos.ne'⟩
  obtain ⟨e⟩ := nonempty_algEquiv hc h hn ρ
  exact free_of_matrix rfl (ρ.comp e.symm)

end Goldman

theorem auslanderGoldman : AuslanderGoldman := by
  intro S O M _ _ _ _ _ _ _ _ _ _ _ tr ρ hc hn q _ hq
  obtain ⟨s, hs, hsq⟩ := Set.not_subset.1 hq
  let R := Localization.AtPrime q
  have := RegularLocal.of_isLocalization q R
  have := RegularLocal.uniqueFactorizationMonoid S
  have := RegularLocal.uniqueFactorizationMonoid R
  have : CharZero R := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective S R)
  have := ReflexiveModule.of_isBaseChange (isBaseChange S M R)
  have : Free R (R ⊗[S] M) := Goldman.free (Goldman.baseChange_comm R hc)
    (Goldman.one_mem_baseChange R hs (IsLocalization.map_units R (⟨s, hsq⟩ : q.primeCompl)))
    (by simp [Algebra.TensorProduct.one_def, hn, (isBaseChange S M R).finrank_eq, Algebra.smul_def])
    (AlgHom.liftEquiv S R O _ ((End.baseChangeHom S R M).comp ρ))
  exact .of_equiv (LocalizedModule.equivTensorProduct q.primeCompl M).symm

end MainClauses.AnabelianReciprocity.Tower.Cyclic
