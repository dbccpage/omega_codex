import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.SmoothPoint
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.GenericBlock
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Blocks.JetLifting
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
variable {E : Scal O} {R : ArtinLocalAlgebra E.κ} {V : ℕ → Ideal (𝔹 O D)} {m k b : ℕ}

structure IsArc (m : ℕ) (y : Tay E (𝔹 O D) R) : Prop where
  gen : Algebra.adjoin E.κ {y.f (uB O D).w} = ⊤
  len : ∀ k, y.f (uB O D).w ^ k = 0 ↔ m ≤ k
  blk : blks O D ≤ y.ker
  δ : ∀ v g i, y.f ((uB O D).δ v g i) = algebraMap _ _ (y.pt ((uB O D).δ v g i))

structure Fine (S : D.K.Lev) (n b : ℕ) (𝔷 : Ideal (PlainUniversalRingEmpty O D (n + n + 1))) : Prop where
  seg : IsSeg D 0 n b
  ge : conditionSolutionIdeal O 0 D.F (tied₀ D b n) S ≤ 𝔷
  t : ∀ j : Fin (n + n + 1), j.1 ≠ n → (uP O D Empty _).t j ∉ 𝔷
  avoids : (uP O D Empty _).Avoids O 1 𝔷
  par : SmoothAt (plainLocalToUniversal O D Empty _) (plainLocalIdeal O D 0 D.F) (plainSolutionIdeal O 0 D.F S) 𝔷
  all : SmoothAt (plainLocalToUniversal O D Empty _) (plainLocalIdeal O D 0 D.K.G) (plainSolutionIdeal O 0 D.K.G S) (𝔷.comap (toK O D Empty _))

theorem RealPair.genericBlockIdeal_eq : genericBlockIdeal O D = (sat (conditionLocalIdeal₂ O (2 * D.b) { blk D 0 with zero := .univ }) (conditionLocalIdeal₂ O _ (.diag { blk D 0 with zero := .univ }))).comap
    (((uQ O D Empty _).block D 0).hom O) := by rw [← LocalBlocks₂.gen_spec.2, LocalBlocks₂.bL]

variable (B : Bases O A)

theorem Bases.block_P (s : IsSeg D 0 n b) : ∀ᶠ S in far A, (B.P 0 n b S).comap (blockP O D n b) = genericBlockIdeal O D := by
  filter_upwards [Lo.eventually_far_un (B.isBase 0 n)] with S U
  rw [RealPair.genericBlockIdeal_eq, RealPair.generic_block B (by omega), blockP, ← RealPair.block_comp s.le RealPair.uQ_co_mem_maximalIdeal Lo.map_plainLocalToUniversal, ← Ideal.comap_comapₐ, P,
    (U.isLocus Lo.par_blk (Lo.blk_core.trans U.core)).comap]
  exact RealPair.generic_block B s.le (blk D b).zero

theorem Bases.block_Z (s : IsSeg D 0 n b) : ∀ᶠ S in far A, ∀ b' ∈ [b, n + 1 + b], (B.Z 0 n b S).comap (blockP O D _ b') = genericBlockIdeal O D := by
  filter_upwards [Lo.eventually_far_un (B.isBase 0 (n + n + 1)), B.block_P s, B.sub_Z s] with S U e sub b' m
  obtain ⟨i, rfl⟩ : ∃ i, b' = RealPair.leg n b i := by simpa using m
  have Z : IsLocus _ _ S (B.Z 0 n b S) := U.isLocus (Lo.par_z s.le) (Lo.z_core.trans U.core)
  rw [← e, ← sub]
  generalize B.Z 0 n b S = 𝔷 at Z
  obtain ⟨pr, ge⟩ := Z.min.1
  have : IsNoetherianRing (_ ⧸ 𝔷) := FlaggedLoci.noeth (le_sup_left.trans ge) (have := (RealPair.std_zero_F (D := D) (n := n + n + 1)).isCNL_quotient_plainSolutionIdeal₂ (O := O) (S := S); inferInstance)
  obtain ⟨E, z, l, rfl, -⟩ := exists_scal (p := p) (𝔭 := 𝔷) Z.p_mem.1 Polynomial.monic_one
  exact Ideal.ext fun r => (AlgHom.congr_fun (RealPair.block_leg s.le l (.of l RealPair.std_zero_F ge) (.of ge (fun _ => .inl) rfl fun j => mt (Z.t_mem j).1) i) r).congr_left (z := 0)

theorem Bases.fine (s : IsSeg D 0 n b) : ∀ᶠ S in far A, ∃ u ∉ B.Z 0 n b S, ∀ 𝔷 : Ideal _, 𝔷.IsPrime → B.Z 0 n b S ≤ 𝔷 → u ∉ 𝔷 → Fine S n b 𝔷 := by
  have h := B.isBase 0 (n + n + 1)
  filter_upwards [Lo.eventually_far_un h, RealPair.smooth_toK h (Lo.par_z (a := 0) s.le) nofun fun _ => Lo.z_core] with S U K
  have Z := U.isLocus (Lo.par_z s.le) (Lo.z_core.trans U.core)
  obtain ⟨pr, ge⟩ := Z.min.1
  obtain ⟨u, hu, av⟩ := RealPair.avoids_open pr Z.avoids
  obtain ⟨v, hv, par⟩ := (U.smooth.mono pr (le_sup_left.trans ge) Z.le).isOpen
  obtain ⟨w, hw, all⟩ := K.isOpen
  have key {ι U : Type} [Fintype ι] [CommRing U] {𝔭 : Ideal U} (_ : 𝔭.IsPrime) {f : ι → U} (h : ∀ a, f a ∉ 𝔭) : ∃ u ∉ 𝔭, ∀ a, f a ∣ u :=
    ⟨∏ a, f a, 𝔭.primeCompl.prod_mem fun a _ => h a, fun a => Finset.dvd_prod_of_mem f (Finset.mem_univ a)⟩
  obtain ⟨t, ht, d⟩ := key pr fun j : {j : Fin (n + n + 1) // j.1 ≠ n} => mt (Z.t_mem j.1).1 j.2
  refine ⟨_, pr.mul_notMem ht (pr.mul_notMem hu (pr.mul_notMem hv (mt Ideal.mem_comap.2 hw))), fun 𝔷 q le m => ?_⟩
  have l := le_sup_left.trans (ge.trans le)
  simp only [q.mul_mem_iff_mem_or_mem, not_or] at m
  exact ⟨s, (sup_le_sup_left RealPair.tied_le_z _).trans (ge.trans le), fun j ne e => m.1 (𝔷.mem_of_dvd (d ⟨j, ne⟩) e), av 𝔷 m.2.1, par 𝔷 q l m.2.2.1,
    all _ (q.comap _) (fun _ m => l (RealPair.std_zero_F.plainSolutionIdeal_le_comap_toK m)) m.2.2.2⟩

variable (hV : RankInduction₂.IsLocal V (genericBlockIdeal O D))
include hV

theorem HasArc.exists_arc (h : HasArc V m) (pos : 0 < m) : ∃ u ∉ genericBlockIdeal O D, ∀ (E : Scal O) (z : 𝔹 O D →ₐ[O] E.Λ), IsLocalHom z →
    genericBlockIdeal O D ≤ RingHom.ker z → z u ≠ 0 → ∃ (R : _) (y : Tay E _ R), y.pt = z ∧ IsArc m y ∧ V m ⊔ parallelBlockIdeal O D ≤ y.ker := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 pos
  obtain ⟨u, hu, H⟩ := LocalBlocks₂.exists_arc hV h
  refine ⟨u, hu, fun E z l ge ne => ?_⟩
  obtain ⟨R, _, y, J, rfl, le, rfl, δ⟩ := H E z l ge ne
  exact ⟨R, y, rfl, ⟨J.gen, J.len, (hV.ge _).trans (le_sup_left.trans le), congrFun₃ δ⟩, le⟩

end ArtinAllFields.EF.LocalAtP
