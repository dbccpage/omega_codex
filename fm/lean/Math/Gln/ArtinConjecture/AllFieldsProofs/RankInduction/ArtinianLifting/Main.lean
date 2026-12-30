import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ArtinianLifting.InvariantSetLift
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ArtinianLifting.LocalLifts
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ArtinianLifting.Characters
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ArtinianLifting.Correction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftOfKilledObstruction
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinAllFields.Gal.Pres ArtinSoluble ArtinSoluble.CA DiscreteCohomology Dual Filter IsLocalRing TensorProduct ArtinAllFieldsProofs.BasePointObstruction

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {𝔶 : Ideal (𝒰 O D.K n)}

theorem lift_of_killed' {R₀ : Type} [CommRing R₀] [IsCNL R₀] [Finite (ResidueField R₀)] (φ : R₀ →+* 𝒰 O D.K n ⧸ 𝔶) [IsLocalHom φ] (X : D.K.G →* MatrixVectorAlgebra n R₀) (l₀ : R₀)
    (lam₀ : 𝒰 O D.K n) (hφ : φ l₀ = Ideal.Quotient.mk 𝔶 lam₀)
    (hX : ∀ g, (X g).map φ = MatrixVectorAlgebra.mk ((xbar 𝔶).x g).y fun j => ((xbar 𝔶).x g).e j * tail j ((xbar 𝔶).x g⁻¹).y)
    (S₀ S : D.K.Lev) (hS₀ : core O n D S₀ ≤ 𝔶) (hle : S₀ ≤ S) (hA : D.IsLevel A.set S) (hdeep : S.IsDeep)
    (C : Type) [CommRing C] [Algebra O C] [IsCNL C] [IsArtinianRing C] (N : Ideal C) (g : 𝒰 O D.K n →ₐ[O] C) [IsLocalHom g]
    (hN : N * N = ⊥) (h𝔶 : ∀ y ∈ 𝔶, ∀ z ∈ N, g y * z = 0) (hI : ∀ r ∈ sols O n S, g r ∈ N)
    (hl : ∀ c ∈ locs O D.K n, g (toLoc O D.K n c) = 0)
    [Module R₀ N] (hact : ∀ (r : R₀) (u : 𝒰 O D.K n) (z : N), φ r = Ideal.Quotient.mk 𝔶 u → ((r • z : N) : C) = g u * z) :
    ∃ (N₀ : Submodule R₀ N) (_ : Finite N₀) (σ : Type) (_ : Fintype σ) (v : σ → Place p)
      (c : D.K.G → D.K.G → (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀)) (t : σ → D.K.G → (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀)),
      IsReps D.K.K S.set v ∧ (∀ i, (D.K.prime (v i)).place = v i) ∧
      c ∈ DiscreteCohomology.Z2 (obstructionRep X N₀) ⊤ ∧ (∀ w ∉ S.set, Unram2 ⊤ w c) ∧ (∀ i, SmoothOn (v i).D (t i)) ∧
      (∀ i (a b : D.K.G), ↑a ∈ (v i).D → ↑b ∈ (v i).D → c a b = obstructionRep X N₀ a (t i b) - t i (a * b) + t i a) ∧
      (∀ u : D.K.G → (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀), SmoothOn ⊤ u → (∀ w ∉ S.set, ∀ a j : D.K.G, (j : 𝔾 p) ∈ w.I → u (a * j) = u a) →
        (∀ a b, l₀ ^ 6 • c a b = obstructionRep X N₀ a (u b) - u (a * b) + u a) →
        (∀ i, (fun a => l₀ ^ 6 • t i a) - u ∈ locCond' X N₀ S₀ (v i)) →
        ∃ P : Sol D.K n (TwistedSquareZeroRing N (g (lam₀ ^ 6))), IsSol S P ∧
          (∀ a, P.co (.loc a) = ιT N (g (lam₀ ^ 6)) (g (Ser.X O (SCo.loc a)))) ∧
          ∀ a, P.co a - ιT N (g (lam₀ ^ 6)) (g (Ser.X O a)) ∈ twKer N (g (lam₀ ^ 6))) ∧
      ∃ (M₁ : Type) (_ : AddCommGroup M₁) (_ : Finite M₁) (π : (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) →+ M₁) (u₁ : D.K.G → M₁) (e : ℕ),
        (∀ m : M₁, p ^ e • m = 0) ∧ (∀ m : N₀, p ^ e • m = 0) ∧ (∀ g m, π (obstructionRep X N₀ g m) = π m) ∧ SmoothOn ⊤ u₁ ∧
        (∀ w ∉ S.set, ∀ a j : D.K.G, (j : 𝔾 p) ∈ w.I → u₁ (a * j) = u₁ a) ∧
        (∀ a b, π (c a b) = u₁ b - u₁ (a * b) + u₁ a) ∧
        (∀ i, Wild (D.K.prime (v i)) → ∃ χ : D.K.G → M₁, (∀ a b : Dec (D.K.prime (v i)), χ (a * b) = χ a + χ b) ∧
          SmoothOn (v i).D χ ∧ (∀ a : Dec (D.K.prime (v i)), ↑a ∈ Tors (D.K.prime (v i)) → χ a = 0) ∧
          ∀ a : D.K.G, ↑a ∈ (v i).D → π (t i a) - u₁ a = χ a) ∧
        ∀ (ē : N₀ →+ ZMod (p ^ e)) (j : Fin (n + 1)), ∃ ê : M₁ →+ ZMod (p ^ e), ∀ (x : MatrixVectorAlgebra n R₀) (z : N₀),
          ê (π (x ⊗ₜ[R₀] z)) = ē ((∑ i : Fin (n + 1) with j.1 ≤ i.1, x.y i i) • z) := by
  classical
  have hNt : N ≠ ⊤ := ne_top N hN
  obtain ⟨σ, hσ, v, hv, hpl⟩ := reps (D := D) S
  have hPN := sol_mod (O := O) (n := n) S C N g hNt hI
  obtain ⟨x₀, hlc, h1, -, hmodP, hdef, hinv⟩ :=
    set_lift_inv S C N _ hPN ((uS O D.K n).map g).t (fun _ => rfl)
  have hmod : ∀ a, (x₀ a).map (Ideal.Quotient.mk N) = (((uS O D.K n).map g).x a).map (Ideal.Quotient.mk N) :=
    fun a => (hmodP a).trans rfl
  have ht : ∀ j, ∀ z ∈ N, ((uS O D.K n).map g).t j * z = 0 := fun j z hz => h𝔶 _ (hS₀ (t_mem_core S₀ j)) z hz
  have hPcL : IsLoc ((uS O D.K n).map g).toLoc := loc_exact C g hl
  have hPN' : IsSol S (((uS O D.K n).map g).map (Ideal.Quotient.mk N)) := hPN
  have hW := fun i (hw : Wild (D.K.prime (v i))) => wild_lift S C N _ hPcL hPN' x₀ hmod ⟨_, hw⟩
    (fun c => by rw [Sol.map_j, Rep.val_map]; exact fun u => Rep.universalSolution_coord_mem_maximalIdeal (SCo.j ⟨_, hw⟩ c) (u.of_map g _))
  have hT := fun i (hw : ¬ Wild (D.K.prime (v i))) =>
    tame_lift S hdeep C N _ hPN' x₀ hmod ⟨_, hw⟩ (mem_primes S _ (hv.mem i)) (p_mem C g)
      (fun a c => by rw [Sol.map_x, Rep.val_map]; exact fun u => Rep.universalSolution_coord_mem_maximalIdeal (SCo.x a c) (u.of_map g _))
  let y : σ → D.K.G → El n C := fun i =>
    if hw : Wild (D.K.prime (v i)) then (hW i hw).choose else (hT i hw).choose
  have hyW : ∀ i (hw : Wild (D.K.prime (v i))), y i = (hW i hw).choose := fun i hw => dif_pos hw
  have hyT : ∀ i (hw : ¬ Wild (D.K.prime (v i))), y i = (hT i hw).choose := fun i hw => dif_neg hw
  have hylc : ∀ i, IsLocallyConstant (y i) := by
    intro i
    by_cases hw : Wild (D.K.prime (v i))
    · rw [hyW i hw]; exact (hW i hw).choose_spec.1
    · rw [hyT i hw]; exact (hT i hw).choose_spec.choose_spec.1
  have hyh : ∀ i a b, ↑a ∈ (v i).D → ↑b ∈ (v i).D → y i (a * b) = groupLaw₂ ((uS O D.K n).map g).t (y i a) (y i b) := by
    intro i a b ha hb
    rw [← hpl i] at ha hb
    by_cases hw : Wild (D.K.prime (v i))
    · rw [hyW i hw]; exact (hW i hw).choose_spec.2.1 a b ha hb
    · rw [hyT i hw]; exact (hT i hw).choose_spec.choose_spec.2.1 a b ha hb
  have hy : ∀ i a, ↑a ∈ (v i).D → (y i a).map (Ideal.Quotient.mk N) = (x₀ a).map (Ideal.Quotient.mk N) := by
    intro i a ha
    rw [← hpl i] at ha
    by_cases hw : Wild (D.K.prime (v i))
    · rw [hyW i hw]; exact (hW i hw).choose_spec.2.2.1 a ha
    · rw [hyT i hw]; exact (hT i hw).choose_spec.choose_spec.2.2.1 a ha
  have hres := resid_of_map_quotient_eq φ X hX S₀ hS₀ C N g hN h𝔶 hact x₀ hmod
  have hx₀r : ∀ a, x₀ a - 1 ∈ el (maximalIdeal C) := fun a => res_triv_of_mod N hNt _ _ (hmod a) (res_triv C g a)
  have hunit : ∀ a j, IsUnit (tail j (x₀ a).y) := fun a j => tail_unit _ (hx₀r a) j
  have hXu : ∀ a j, IsUnit (tail j (X a).y) := fun a j => tail_unit_X X a j
  obtain ⟨N₀, hN₀, c, s, hc, hs, hZ2, hUnr, hsm, hdc⟩ := descend X S C N hN (finite_span φ C N g hact) _ ht x₀ hlc h1 hinv
    (inertia_conj S) hres hunit hXu hdef v y hylc hy hyh
  have := hN₀
  have htors : ∀ i, Wild (D.K.prime (v i)) → ∀ a : D.K.G, a ∈ Tors (D.K.prime (v i)) →
      Matrix.det (toMat ((uS O D.K n).map g).t (y i a).y) = 1 ∧ ∀ j, El.a ((uS O D.K n).map g).t (y i a) j = 1 := by
    intro i hw a ha
    rw [hyW i hw]; exact (hW i hw).choose_spec.2.2.2.2 a ha
  have hwild : ∀ i (hw : Wild (D.K.prime (v i))) (a : Dec (D.K.prime (v i))),
      groupLaw₂ ((uS O D.K n).map g).t (y i a) (((uS O D.K n).map g).j ⟨_, hw⟩) =
        groupLaw₂ ((uS O D.K n).map g).t (((uS O D.K n).map g).j ⟨_, hw⟩) (((uS O D.K n).map g).c ⟨_, hw⟩ a) := by
    intro i hw a
    rw [hyW i hw]; exact (hW i hw).choose_spec.2.2.2.1 a
  have htame : ∀ i (hw : ¬ Wild (D.K.prime (v i))), ∃ η' : Fin (n + 1) → C,
      (∀ k, Ideal.Quotient.mk N (η' k) = Ideal.Quotient.mk N (((uS O D.K n).map g).η ⟨_, hw⟩ k)) ∧
      (y i (tau (D.K.prime (v i)))).y = 1 + orderPolyShift ((uS O D.K n).map g).t η' (y i (frob (D.K.prime (v i)))).y := by
    intro i hw
    rw [hyT i hw]
    exact ⟨(hT i hw).choose_spec.choose, (hT i hw).choose_spec.choose_spec.2.2.2⟩
  refine ⟨N₀, hN₀, σ, hσ, v, c, s, hv, hpl, hZ2, hUnr, hsm, hdc, ?_, ?_⟩
  · intro u hu hunr hdu hloc
    exact correct φ X l₀ lam₀ hφ hX S₀ S hS₀ hle hA hdeep C N g hN h𝔶 hI hl hact x₀ hlc h1 hinv hmod N₀ c hc v hv hpl
      y hylc hyh s hs hwild htame u hu hunr hdu hloc
  · exact chars X S C (p_mem C g) N hN _ ht x₀ hlc h1 hinv (inertia_conj S) hres hunit hXu hx₀r N₀ c hc v hpl y hylc hyh
      s hs htors

end ArtinAllFieldsProofs.LiftOfKilledObstruction
