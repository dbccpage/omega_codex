import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Family
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.BranchLemmas.UniversalEigenline
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} {𝔞 : LevelAlphabet 𝔱 S} {𝔦 : Ideal (𝒰 (OO W) D.K n)}

set_option maxHeartbeats 800000 in
theorem LevelAlphabet.Edge.branch_arc (E : 𝔞.Edge A 𝔶 b C 𝔦) (h : 𝔞.AtEdge 𝔶 b C 𝔦) (a : 𝔞.Arc 𝔶 b C 𝔦) :
    letI P := fun m => C.prod (𝔱.family C.k b S (hecke ((blk D b).locus (summand 𝔶 C.c C.k) S)) m) (hecke (Cond.locus {} (summand 𝔶 C.c' C.k') S))
    ∃ β : Branch (𝔱.family n (C.c + b) S (hecke ((blk D (C.c + b)).locus 𝔶 S))) ((blk D (C.c + b)).locus 𝔶 S) 𝔦, β.Meets C P ∧
      (∀ m, ∀ r ∈ P m, a.g (C.in₀ _ _ (uT _ _ n).w) ^ m ∣ a.g r) ∧ ∃ φ : β.B →+* a.R, (∀ r, φ (algebraMap _ _ r) = a.g (C.in₀ _ _ r)) ∧
      ∀ x (c u : 𝒰 (OO W) D.K n), algebraMap _ _ u * β.π x = algebraMap _ _ c → a.s u * residue _ (φ x) = a.s c := by
  have U := E.whole.unob
  have N := Branches₂.nice_blk U (Branches₂.std_edgeDivisor (C.c + b) C.edge)
  have ch := mt (U.p_mem (U.at_of_std (Branches₂.std_edgeDivisor (C.c + b) C.edge))).1 id
  rw [← E.eq] at N ch
  have pr := N.prime
  have : CharZero (ResidueField a.R) :=
    have := TowerConstituents.charZero_gen ch; (BranchLemmas.exists_gen a.s a.ker_s).elim fun σ _ => charZero_of_injective_ringHom σ.injective
  obtain ⟨ribbonData, fin, -⟩ := E.whole.ribbon rfl
  have : IsNoetherianRing (OO (𝔱.fr n S).Λ) := (𝔱.fr n S).exists_equiv.elim fun e _ => (Ser.exists_equiv (O := OO W) (σ := Fin (𝔱.fr n S).r)).elim fun e' _ =>
    isNoetherianRing_of_ringEquiv _ (RingEquiv.trans e e'.toRingEquiv).symm
  have wY := BranchToFlatRibbon.w_mem ribbonData
  have no := BranchLemmas.noeth_of_finite fin
  obtain ⟨dom, germ, δ, ε, hδ, hε, εm⟩ := BranchLemmas.exists_germ (Branches₂.nice U (Branches₂.std_blk _)).prime N.ge a.ker_s
  obtain ⟨B, _, _, π, φ, _, β, z, c, red, t⟩ := BranchLemmas.exists_branch E h a.ker_s a.whole (LevelAlphabet.misses E.whole.toReady N ch E.good) rfl ribbonData no dom germ hε
  have d := C.data₃_comp (O := OO W) (D := D)
  simp only [AlgHom.ext_iff, AlgHom.comp_apply] at d
  have k (r) : residue a.R (a.g r) = 0 ↔ C.data₃ _ _ r ∈ 𝔦 := by rw [a.ov]; exact SetLike.ext_iff.1 a.ker_s _
  have k₀ (r) : residue a.R (a.g (C.in₀ _ _ r)) = 0 ↔ data _ _ n r ∈ 𝔦 := by rw [k, d.1]
  have rib₁ := (E.ours.ribbon rfl).1
  have dv := E.ours.dvd rfl (BranchLemmas.inner E.ours le_rfl) E.ours.pure E.ours.good (s := a.s.comp (C.constituentSubMap _ _).toRingHom) (by rw [← RingHom.comap_ker, a.ker_s]; exact E.comap_eq_locus) a.ours
  generalize 𝔱.family C.k b S (hecke ((blk D b).locus (summand 𝔶 C.c C.k) S)) = I₁ at rib₁ dv ⊢
  obtain ⟨an, pw, fl, dv⟩ := BranchLemmas.prod_facts rib₁ (C.in₁ _ _).toRingHom (P := fun m => C.prod (I₁ m) (hecke (Cond.locus {} (summand 𝔶 C.c' C.k') S)))
    (Q := C.prod ⊥ (hecke (Cond.locus {} (summand 𝔶 C.c' C.k') S))) (fun m => by rw [Cut.prod, Cut.prod, Ideal.map_bot, bot_sup_eq, sup_assoc]; rfl)
    (w' := C.in₀ _ _ (uT _ _ n).w) (Ideal.mem_sup_right (Ideal.subset_span Cut.Eqn.w)) (RingHom.ker_isPrime ((residue a.R).comp a.g))
    (fun r (m : residue a.R (a.g (C.in₁ _ _ r)) = 0) => by rw [k, d.2.1] at m; exact E.comap_eq_locus.le m) a.prod dv
  have le := Branches₂.prod_mono C (bot_le (a := I₁ 1)) (le_refl (hecke (Cond.locus {} (summand 𝔶 C.c' C.k') S)))
  have H := BranchLemmas.hasTheta 𝔞 E.other
  have rg := BranchLemmas.sum_rigid H le E.whole.base E.whole.level (ρ := (residue a.R).comp a.g) (fun r m => N.le ((k₀ r).1 m))
    fun r (m : residue a.R (a.g (C.in₂ _ _ r)) = 0) => by rw [k, d.2.2] at m; exact E.other_eq.le m
  have := β.unram
  refine ⟨⟨B, π, β.comm, β.ker, β.reg, β.mem, β.birat⟩, ?_, dv, φ, c, fun (x : B) c u e => ?_⟩
  · let := (C.in₀ (OO W) D.K).toRingHom.toAlgebra
    obtain ⟨Φ, h₁, h₂⟩ := BranchLemmas.meets (T := 𝕋 (OO W) D.K n) _ no z φ a.g c an pw fl a.w ((k₀ _).2 (N.ge wY)) dv (BranchLemmas.sum_finite H le) rg
      (fun R _ _ _ ψ g σ e₀ e₁ e₂ l r m => t R ψ g σ e₀ e₁ (fun x => by rw [e₂, a.ov])
        ((Branches₂.prod_mono C bot_le (Ideal.comap_mono (TowerConstituents.nice E.other).ge)).trans l) (l (by simpa only [pow_one] using pw 1)) r ((k₀ r).1 m))
      δ (ε.comp π) ((algebraMap _ _).comp (C.data₃ (OO W) D.K).toRingHom) red fun x => (hδ _).trans (a.ov x).symm
    exact ⟨Φ, fun x y e => (h₁ x).trans ((congrArg ε e).trans (εm y)), h₂⟩
  · change a.s u * residue a.R (φ x) = _
    rw [← red, ← hε, ← hε, ← map_mul]; exact congrArg _ e

theorem LevelAlphabet.Edge.branch (E : 𝔞.Edge A 𝔶 b C 𝔦) (h : 𝔞.AtEdge 𝔶 b C 𝔦) (a : 𝔞.Arc 𝔶 b C 𝔦) :
    ∃ β : Branch (𝔱.family n (C.c + b) S (hecke ((blk D (C.c + b)).locus 𝔶 S))) ((blk D (C.c + b)).locus 𝔶 S) 𝔦, β.Meets C fun m =>
      C.prod (𝔱.family C.k b S (hecke ((blk D b).locus (summand 𝔶 C.c C.k) S)) m) (hecke (Cond.locus {} (summand 𝔶 C.c' C.k') S)) := (E.branch_arc h a).imp fun _ => And.left

end ArtinAllFields.EF.RankInduction₂.Purity₃
