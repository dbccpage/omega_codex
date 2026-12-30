import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BlockInduction
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.OrdinaryRatio
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Blocks.Solutions
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.JetComparison.GermDescent
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
open scoped TensorProduct
variable {𝔜 : Chain O A} {E : Scal O} {R : ArtinLocalAlgebra E.κ}

abbrev fst (z : PlainUniversalRingEmpty O D (2 * D.b + 2 * D.b + 1) →ₐ[O] E.Λ) : PlainUniversalRingEmpty O D (2 * D.b) →ₐ[O] E.Λ := z.comp (subSolutionHom O D _ 0 _)

section
variable (𝔜) (B : Bases O A) (V : ℕ → Ideal (𝔹 O D)) (S : D.K.Lev) (m : ℕ)

def Unmixed (b : ℕ) (z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ) : Prop := ∀ k ≤ m, HasArc V k →
  ∀ {R} (x : Tay E _ R), x.pt = z → parallelPartIdeal V S k n b ≤ x.ker → sat (parallelPartIdeal V S k n b) (B.P 0 n b S) ≤ x.ker

structure Near (z : PlainUniversalRingEmpty O D (2 * D.b + 2 * D.b + 1) →ₐ[O] E.Λ) : Prop extends Fine S (2 * D.b) 0 (RingHom.ker z) where
  spans : SpansAt (fun g : D.Γ => (uP O D Empty _).r g) ⊤ (RingHom.ker z)
  block : z.comp (blockP O D _ 0) = ((fst z).comp (comps O D _)).comp (blockAlgHom O D)
  unmixed : ∀ b ∈ [0, D.N], Unmixed B V S m b z
  unmixed₁ : Unmixed B V S m 0 (fst z)
  onC : ∀ {R} (x : Tay E _ R), x.pt = (fst z).comp (toK O D Empty _) → (sheet 𝔜 S _).comap (plainToLadder O D _) ≤ x.ker →
    x.sol.toPar = x.const.toPar → onC V S m _ 0 ≤ x.ker
  lift : ∀ {R} (y : Tay E (𝔹 O D) R), y.pt = z.comp (blockP O D _ 0) → V m ⊔ parallelBlockIdeal O D ≤ y.ker → ∃ x : Tay E _ R, x.pt = fst z ∧
    parallelPartIdeal V S m _ 0 ≤ x.ker ∧ x.comp (blockP O D _ 0) = y ∧ ∀ v ∉ DistinguishedWildPrimes D, x.sol.δ v = x.const.δ v
end

variable {B : Bases O A} {V : ℕ → Ideal (𝔹 O D)} {m : ℕ}

theorem NearRatio.map_block : (uB O D).map (blockP O D (2 * D.b) 0) = (uP O D Empty _).block D 0 :=
  Blk.map_hom (Rep.block_mem D (fun a => Pl.uP_mem' (O := O) (D := D) (J := Empty) (n := 2 * D.b) (.inl (.loc a))) (by omega))

theorem Tay.block_sol (x : Tay E (PlainUniversalRingEmpty O D (2 * D.b)) R) : x.sol.block D 0 = (uB O D).map (x.comp (blockP O D _ 0)).f := by
  refine Eq.trans ?_ (congrArg (Blk.map x.f) NearRatio.map_block).symm
  rw [Tay.sol]
  generalize uP O D Empty (2 * D.b) = P
  refine Blk.ext rfl rfl (funext₂ fun v g => ?_)
  ext i k
  simp only [Loc.block, Blk.map_c]
  split_ifs <;> simp [toMat, wt, blockParameter₂, apply_ite x.f, apply_dite x.f]

theorem Tay.sol_dat_comp_toK (x : Tay E (PlainUniversalRingEmpty O D n) R) : (x.comp (toK O D Empty n)).sol.dat = x.sol.dat := by
  rw [Tay.sol, Tay.comp_f, NearRatio.map_comp_toK]; rfl
theorem IsArc.δ_sol {x : Tay E (PlainUniversalRingEmpty O D (2 * D.b)) R} (a : IsArc m (x.comp (blockP O D _ 0))) (u : DistinguishedWildPrimes D) : x.sol.δ u = x.const.δ u := by
  ext g i
  have e : blockP O D (2 * D.b) 0 ((uB O D).δ u g i) = (uP O D Empty _).δ u g (sh 0 i) := congrArg (Blk.δ · u g i) NearRatio.map_block
  have := a.δ u g i
  rw [Tay.comp_f, Tay.comp_pt, AlgHom.comp_apply, AlgHom.comp_apply, e, show sh 0 i = i by simp [sh]] at this
  exact this

set_option maxHeartbeats 600000 in
variable (𝔜 B) in
theorem near (h : RankInduction₂.IsLocal V (genericBlockIdeal O D)) (pos : 0 < m) : ∀ᶠ S in far A, (B.Z 0 (2 * D.b) 0 S).IsPrime ∧ ∃ f ∉ B.Z 0 (2 * D.b) 0 S,
    ∀ (E : Scal O) (z : _ →ₐ[O] E.Λ), IsLocalHom z → B.Z 0 (2 * D.b) 0 S ≤ RingHom.ker z → z f ≠ 0 → Near 𝔜 B V S m z := by
  have s : IsSeg D 0 (2 * D.b) 0 := by constructor <;> simp
  filter_upwards [B.fine s, RealPair.locus_Z B s, RealPair.locus_P B (2 * D.b), B.sub_Z s, RealPair.onto_P B s, RealPair.onto_Z B s, LocalBlocks₂.unmixed h B s m,
    eventually_all.2 fun i => LocalBlocks₂.unmixed h B (RealPair.seg_leg s i) m, Lo.eventually_far_un (B.isBase 0 (2 * D.b)), (𝔜.base 0 (2 * D.b)).eventually_isUnobstructed]
    with S ⟨f₁, h₁, fine⟩ LZ LP sub oP oZ u₁ u₂ un U
  have q := (oZ 0).prime
  have ge := (LP 0).min.1.2
  obtain ⟨f₂, h₂, sp⟩ := InnerPoints.exists_span (B.isBase 0 _).prime (B.isBase 0 (2 * D.b + 2 * D.b + 1)).spans
  choose f₃ h₃ u₂ using fun i => u₂ i _ (oZ i)
  obtain ⟨g₁, k₁, u₁⟩ := u₁ _ oP
  obtain ⟨g₂, k₂, sm⟩ := (un.smooth.mono oP.prime (le_sup_left.trans ge) (LP 0).le).isOpen
  have k₃ : ∏ j, (uP O D Empty _).t j ∉ B.P 0 (2 * D.b) 0 S := fun h => let ⟨j, _, h⟩ := oP.prime.prod_mem_iff.1 h; ((LP 0).t_mem j).1 h
  have k := oP.prime.mul_notMem k₁ (oP.prime.mul_notMem k₂ k₃)
  rw [← subSolutionHom] at sub
  rw [← sub, Ideal.mem_comap] at k
  refine ⟨q, _, q.mul_notMem h₁ (q.mul_notMem (mt (LZ.le ·) h₂) (q.mul_notMem (h₃ 0) (q.mul_notMem (h₃ 1) k))), fun E z l le ne => ?_⟩
  simp only [map_mul, mul_ne_zero_iff, map_prod, Finset.prod_ne_zero_iff] at ne
  simp only [← AlgHom.comp_apply] at ne
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇⟩ := ne
  have f := fine _ (RingHom.ker_isPrime z) le n₁
  have lP : B.P 0 _ 0 S ≤ RingHom.ker (fst z) := by rw [← sub]; exact Ideal.comap_mono le
  have l' : IsLocalHom (fst z) := RealPair.loc_comp l _
  replace ge := ge.trans lP
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 pos
  have e := RealPair.block_leg s.le l (.of l RealPair.std_zero_F f.ge) (.of f.ge le_rfl rfl f.t) 0
  rw [show RealPair.leg (2 * D.b) 0 0 = 0 by simp [RealPair.leg]] at e
  refine ⟨f, ⟨f₂, n₂, fun y _ => Submodule.mem_sup_left (sp y)⟩, by rw [e, LocalBlocks₂.block_comps l' ge, LocalBlocks₂.bL, blockAlgHom],
    (RealPair.leg_iff (n := 2 * D.b) (b := 0)).2 (Fin.forall_fin_two.2 ⟨u₂ 0 E z n₃, u₂ 1 E z n₄⟩), u₁ E _ n₅,
    fun x pt sh => LocalBlocks₂.on_c l' ge h (by rw [← oP.blk]; exact Ideal.comap_mono lP) x pt ((Rat.JetComparison.parallelIdeal_le_comap_locus U Rat.JetComparison.std_nil).trans sh),
    fun y pt => LocalBlocks₂.exists_sol l' ge h (RealPair.space_sols l' RealPair.std_zero_F (sm _ (RingHom.ker_isPrime _) (le_sup_left.trans ge) n₆))
      (fun j => n₇ j (Finset.mem_univ _)) y (pt.trans e)⟩

theorem Linked.twin {ζ : OrdinaryEigenvalueData 𝔜} (pr : ζ.IsProd S) {u j c z'} {z : PlainUniversalRingEmpty O D (2 * D.b + 2 * D.b + 1) →ₐ[O] E.Λ} [IsLocalHom z]
    (f : Fine S (2 * D.b) 0 (RingHom.ker z)) (l : Linked 𝔜 S u j c (z.comp (toK O D Empty _)) z') {τ : Line ζ.toKind S} {α} {I : Type}
    {χ : I → τ.T.LevelClassGroup →* Oˣ} {𝓡 : Submodule E.κ (I → E.W)} {G : I → Line.Fun O D} (sm : ∀ i, Line.IsSmall (χ i)) (fit : ∀ i, τ.Fits (χ i) z α)
    (r : IsRoot τ.q ((fst z).comp (plainDataHom O D _)) α) (nr : ¬ IsRoot τ.q ((z'.comp (subSolutionHom O D _ D.N (2 * D.b))).comp (plainDataHom O D _)) α)
    (o : ∀ i, ζ.IsOrd τ (χ i) (G i) z α) (g' : OrdinaryEigenvalueData.GoodOrd τ χ 𝓡 z' α) (g : OrdinaryEigenvalueData.GoodOrd τ χ 𝓡 ((fst z).comp (toK O D Empty _)) α)
    {x₁ x₂ : Tay E _ R} (t : Twin S (DistinguishedWildPrimes D \ {u}) (z.comp (toK O D Empty _)) x₁ x₂) :
    OrdinaryEigenvalueData.CoordinatesMem 𝓡 fun i => G i _ 0 E R x₁ α - G i _ 0 E R x₂ α := NearRatio.twin pr f.ge l sm fit r nr o g' g t

end ArtinAllFields.EF.LocalAtP
