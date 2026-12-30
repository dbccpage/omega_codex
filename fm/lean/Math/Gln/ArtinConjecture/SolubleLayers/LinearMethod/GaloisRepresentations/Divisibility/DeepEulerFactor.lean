import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Divisibility.Hartogs
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.AbsolutelyIrreducible
noncomputable section
namespace ArtinSoluble.L.Rep.DeepPrimes
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R]
  {S T : Lev D.K} {θ : Sys D Λ} {v w : Place p} {φ γ : D.GK}

theorem dvd_num {K : LimitField p} {A ν ι : Type} [CommRing A] [CA.IsCNL A] [Algebra A R] [IsLocalRing R] [Fintype ν] [DecidableEq ν]
    [Fintype ι] [DecidableEq ι] [IsEmpty ι] {W : MatRep K.toSubgroup ν R} {S T} (hS : Tame K S) (hW : W.IsRep A S) (hw : w ∉ S)
    (hd : w.IsDeep K) {φ : K.toSubgroup} (hφ : w.IsFrob K φ) (e : T = S ∪ w.prime K) {Q : ι → Marked p} (M : LModel A W T Q) (ℓ) {c}
    (hc : ∀ k, c k ∈ cycles W) (J) : (1 - W φ).det ∣ M.num Q ℓ c J := by
  obtain ⟨τ, hτ⟩ := Cheb.exists_isTau K w
  obtain rfl : T = S ∪ primes K fun _ : Unit => ⟨w, τ, φ⟩ := by rw [e, primes, Set.iUnion_const]
  have hQ : IsNew K S Q := ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩
  obtain ⟨M₀⟩ := nonempty_lModel (ℓ := ℓ) hS hQ hW isEmptyElim
  obtain ⟨v, h⟩ := GModel.num_level (ℓ := ℓ) (P := fun _ : Unit => ⟨w, τ, φ⟩) hS hQ hW isEmptyElim
    ⟨fun _ => ⟨⟨hd.1, hτ, hφ⟩, hd⟩, by simpa, fun _ _ _ _ _ => rfl⟩ M₀ M
  rw [h c hc]; simp [mul_assoc]

theorem tame (h : Roomy S γ) : Tame D.K S.S :=
  ⟨D.p_ne_two, D.E.complex.mono D.K_le_E, S.level, h.two.imp fun _ a => ⟨a.1.1, fun m => a.1.2 (.inl m)⟩⟩

theorem euler_dvd [IsDomain Λ] [IsLocalRing R] {ρ} (h : θ.KuriharaIdentity ρ) (hρ : IsDet ρ θ.H) (hγ : Fix.IsPivot D.B D.toR ρ γ)
    (hb : D.branch Λ θ.b γ = 1) (irr : ρ.IrreducibleAt ⊤ ⊥) (simple : (ρ.poly γ).derivative.eval 1 ≠ 0) (hS : Roomy S γ)
    (hT : Roomy T γ) (hw : w ∉ S.S) (e : T.S = S.S ∪ w.prime D.K) (hd : w.IsDeep D.K) (hφ : w.IsFrob D.K φ) (x : 𝔸 D.B Λ S →+* R)
    (hx : x (univ D.B Λ S γ) = 1) (hu : ∀ a ≠ 0, IsUnit (x (algebraMap Λ _ a))) :
    x (at' D.B S φ ((ρ.poly φ).comp (C (D.branch Λ θ.b φ : Λ) * X))) ∣
      x (at' D.B S φ ((θ.H w).comp (C (D.branch Λ θ.b φ : Λ) * X))) * x (θ.Θ S) := by
  have sub : S.S ⊆ T.S := e ▸ Set.subset_union_left
  rw [← x.map_mul, ← θ.normRel.lower_eq S T sub hS.good hT.good w hw e φ hφ, ← RingHom.comp_apply]
  have y1 (a : Λ) : x.comp (lower D.B sub) (algebraMap Λ _ a) = x (algebraMap Λ _ a) := congrArg x (Fix.push_algebraMap ..)
  have y2 (g : D.GK) : (chi (x.comp (lower D.B sub)) g).1 = x (univ D.B Λ S g) := congrArg x (Fix.push_univ ..)
  generalize x.comp (lower D.B sub) = y at y1 y2
  let _ := (y.comp (algebraMap (Iwasawa Λ (Torus D.K.toSubgroup T.S)) _)).toAlgebra
  have : CA.IsCNL (Iwasawa Λ (Torus D.K.toSubgroup T.S)) := {}
  obtain ⟨r, l, c, v, er, hr, -, hW, -, ⟨z, hz, -⟩, -, H⟩ := h.exists_vector hρ hγ hb hT (x := y) (Units.ext ((y2 γ).trans hx))
    (.id _) (fun _ => rfl) (irr.mono le_rfl fun a m => by_contra fun n => m ((y1 a).symm ▸ hu a n : IsUnit (y _)))
    (by rw [y1]; exact hu _ simple)
  have hQ : IsNew D.K T.S Fin.elim0 := ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩
  obtain ⟨M⟩ := nonempty_lModel (ℓ := fun _ => l) (tame hT) hQ hW isEmptyElim
  obtain ⟨u, k⟩ := H 0 _ ⟨hQ, isEmptyElim, isEmptyElim⟩ M
  have E : x (at' D.B S φ ((ρ.poly φ).comp (C (D.branch Λ θ.b φ : Λ) * X))) = (1 - tw y θ.b r φ).det := by
    rw [show y.comp (algebraMap Λ _) = x.comp (algebraMap Λ _) from RingHom.ext y1] at er
    rw [at', aeval_def, hom_eval₂, ← y2]
    generalize x.comp (algebraMap Λ _) = f at er
    rw [eval₂_comp, eval₂_mul, eval₂_C, eval₂_X, ← eval_map, ← Det.map_poly, er, Det.of_poly, Amitsur.eval_charpolyRev]; simp [tw]
  rw [E, congrFun (Sys.Through.unique ⟨hQ, hT.good, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩ (Sys.isKur_empty hT.good) k) ∅]
  simp only [GModel.delta, Fintype.linearCombination_apply, Pi.smul_apply, Finset.sum_apply, Units.smul_def, smul_eq_mul]
  refine (Finset.dvd_sum fun I _ => (dvd_num (tame hS) ⟨hW.1, hW.2, fun g ⟨s, hs, hg⟩ => ?_⟩ hw hd hφ e M _
    (fun i => Submodule.subset_span ⟨_, hz (I i)⟩) _).mul_left _).mul_left _
  have : univ D.B Λ S g = 1 := by simp [Fix.univ, toTorus, toCl_inertia hs hg]
  simp [tw, y2, this, hr.unr g ⟨s, fun m => hs (Set.union_subset S.level.pPlaces_subset hS.good.R_subset m), hg⟩,
    D.branch_Kω θ.b (D.inertia_mem_Kω hg)]

end ArtinSoluble.L.Rep.DeepPrimes
