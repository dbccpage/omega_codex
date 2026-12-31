import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Models.TransferToAllCoefficients
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Amitsur
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EisensteinLadder.DeterminantLimits
open ArtinSoluble ArtinSoluble.Net ArtinSoluble.Model Filter IsLocalRing Matrix

variable {p : ℕ} [Fact p.Prime] {A R R' G ι α σ : Type} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
  [IsAdicComplete (maximalIdeal A) A] [CommRing R] [Algebra A R] [CommRing R'] [Algebra A R'] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  {ρ : MatRep G ι R}

omit [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] in
theorem alg_mem_adjoin (x : MonoidAlgebra ℤ G) : ρ.alg x ∈ Algebra.adjoin A (Set.range ρ) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | single g c =>
    have : ρ.alg (MonoidAlgebra.single g c) = c • ρ g := by simp [MatRep.alg]
    rw [this]
    exact zsmul_mem (Algebra.subset_adjoin (Set.mem_range_self g)) c

theorem limDet_mem (hρ : ρ.Cont A) (hp : (p : A) ∈ maximalIdeal A) (l : Ultrafilter α)
    (D : α → Matrix σ σ (MonoidAlgebra ℤ G)) (P : Subalgebra A R) (h : ∀ g k, (ρ g).charpolyRev.coeff k ∈ P) :
    (ρ.limMat A l D).det ∈ P :=
  (hρ.tends_det_block hp l D).mem (P := Subalgebra.toSubmodule P) (.of_forall fun a =>
    Amitsur.det_comp_mem ρ.alg P.toSubring (fun _ _ =>
      Amitsur.charpolyRev_mem_of_adjoin P.toSubring P.algebraMap_mem ρ h (alg_mem_adjoin _) _) (D a))

omit [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Algebra A R] [Algebra A R'] in
theorem alg_map (f : R →+* R') (x : MonoidAlgebra ℤ G) : (ρ.map f).alg x = (ρ.alg x).map f := by
  refine RingHom.congr_fun (MonoidAlgebra.ringHom_ext' (f := (ρ.map f).alg) (g := f.mapMatrix.comp ρ.alg) ?_ ?_) x
  · exact RingHom.ext_int _ _
  · exact MonoidHom.ext fun g => by simp [MatRep.alg]

theorem lim_map (hρ : ρ.Cont A) (hp : (p : A) ∈ maximalIdeal A) (f : R →ₐ[A] R') (l : Ultrafilter α) (x : α → MonoidAlgebra ℤ G) :
    (ρ.map f.toRingHom).lim A l x = (ρ.lim A l x).map f := by
  have := (hρ.tends_lim hp l x).map f.mapMatrix.toLinearMap
  refine ((hρ.map f).tends_lim hp l x).unique ?_
  simpa [alg_map] using this

theorem limDet_map (hρ : ρ.Cont A) (hp : (p : A) ∈ maximalIdeal A) (f : R →ₐ[A] R') (l : Ultrafilter α)
    (D : α → Matrix σ σ (MonoidAlgebra ℤ G)) : ((ρ.map f.toRingHom).limMat A l D).det = f (ρ.limMat A l D).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simpa [MatRep.limMat] using congr($(lim_map hρ hp f l fun a => D a i.1 j.1) i.2 j.2)

theorem limDet_extend (hρ : ρ.Cont A) (hp : (p : A) ∈ maximalIdeal A) (B : Type) [CommRing B] [IsNoetherianRing B]
    [IsLocalRing B] [Algebra A B] [Algebra B R] [IsScalarTower A B R] [IsLocalHom (algebraMap A B)] (l : Ultrafilter α)
    (D : α → Matrix σ σ (MonoidAlgebra ℤ G)) : (ρ.limMat B l D).det = (ρ.limMat A l D).det := by
  congr 1
  ext i j
  simp [MatRep.limMat, hρ.lim_extend hp B]

omit [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Algebra A R] in
theorem alg_single (g : G) (c : ℤ) : ρ.alg (MonoidAlgebra.single g c) = (c : R) • ρ g := by
  simp [MatRep.alg, Int.cast_smul_eq_zsmul]

omit [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Algebra A R] in
theorem blockDet_congr {ρ' : MatRep G ι R} (h : ∀ g, (ρ g).charpolyRev = (ρ' g).charpolyRev)
    (D : Matrix σ σ (MonoidAlgebra ℤ G)) : (ρ.block D).det = (ρ'.block D).det := by
  refine (Amitsur.compare ρ.alg ρ'.alg fun x => ?_).2 D
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact zero_mem _
  | add _ _ a b => exact add_mem a b
  | single g c =>
    refine AddSubmonoid.subset_closure ?_
    simp only [Set.mem_setOf_eq, alg_single, Amitsur.charpolyRev_smul, h]

theorem limDet_congr {ρ' : MatRep G ι R} (hρ : ρ.Cont A) (hρ' : ρ'.Cont A) (hp : (p : A) ∈ maximalIdeal A)
    (h : ∀ g, (ρ g).charpolyRev = (ρ' g).charpolyRev) (l : Ultrafilter α) (D : α → Matrix σ σ (MonoidAlgebra ℤ G)) :
    (ρ.limMat A l D).det = (ρ'.limMat A l D).det :=
  (hρ.tends_det_block hp l D).unique (by simpa only [blockDet_congr h] using hρ'.tends_det_block hp l D)

def diagRep (χ : ι → G →* R) : MatRep G ι R where
  toFun g := Matrix.diagonal fun i => χ i g
  map_one' := by simp
  map_mul' g h := by simp

omit [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Algebra A R] in
theorem blockDet_diag (χ : ι → G →* R) (r : ι → MatRep G Unit R) (hr : ∀ i g, r i g () () = χ i g)
    (D : Matrix σ σ (MonoidAlgebra ℤ G)) : ((diagRep χ).block D).det = ∏ i, ((r i).block D).det := by
  have a (x : MonoidAlgebra ℤ G) : (diagRep χ).alg x = Matrix.diagonal fun i => (r i).alg x () () := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb, Matrix.diagonal_add]
    | single g c => simp [alg_single, diagRep, hr, ← Matrix.diagonal_smul]
  have e : (diagRep χ).block D = Matrix.blockDiagonal fun i => Matrix.of fun s t => (r i).alg (D s t) () () := by
    ext ⟨s, i⟩ ⟨t, j⟩
    simp [MatRep.block, a, Matrix.blockDiagonal_apply, Matrix.diagonal_apply]
  rw [e, Matrix.det_blockDiagonal]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Matrix.det_reindex_self (Equiv.prodUnique σ Unit) ((r i).block D)]
  congr 1

theorem limDet_diag (χ : ι → G →* R) (r : ι → MatRep G Unit R) (hr : ∀ i g, r i g () () = χ i g) (hχ : (diagRep χ).Cont A)
    (hr' : ∀ i, (r i).Cont A) (hp : (p : A) ∈ maximalIdeal A) (l : Ultrafilter α) (D : α → Matrix σ σ (MonoidAlgebra ℤ G)) :
    ((diagRep χ).limMat A l D).det = ∏ i, ((r i).limMat A l D).det :=
  (hχ.tends_det_block hp l D).unique (by
    simpa only [blockDet_diag χ r hr] using Tends.prod Finset.univ fun i => (hr' i).tends_det_block hp l D)

omit [IsAdicComplete (maximalIdeal A) A] in
theorem exists_pow_mem (hρ : ρ.Cont A) (hp : (p : A) ∈ maximalIdeal A) {x : G} (hx : IsNilpotent (ρ x - 1))
    {U : OpenNormalSubgroup G} (hU : MonoidHom.ker ρ ≤ U.toSubgroup) : ∃ b : ℕ, x ^ p ^ b ∈ U := by
  let F := Algebra.adjoin A (MonoidHom.mrange ρ : Set (Matrix ι ι R))
  have : Module.Finite A F := by
    refine (Module.Finite.iff_fg (N := Subalgebra.toSubmodule F)).2 ?_
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq]; exact hρ.isCont.fg_span
  let s : G →* F := ρ.codRestrict F fun g => Algebra.subset_adjoin ⟨g, rfl⟩
  have hs : IsCont A s := .of_injective F.val.toLinearMap Subtype.val_injective hρ.isCont
  choose V hV using exists_kerMod hs
  have one {g : G} (h : ∀ n, g ∈ V n) : g ∈ U := hU (congrArg Subtype.val (sub_eq_zero.1 (fil_sep (A := A) fun n => (hV n g).1 (h n))))
  have mono {m n : ℕ} (le : m ≤ n) : (V n : Set G) ⊆ V m := fun g h => (hV m g).2 (fil_anti le ((hV n g).1 h))
  obtain ⟨n, hn⟩ := (U.isOpen.isClosed_compl.isCompact).elim_directed_family_closed (fun n => (V n : Set G))
    (fun n => (V n).isClosed) (Set.disjoint_left.2 fun g a b => a (one (Set.mem_iInter.1 b)))
    fun m n => ⟨max m n, mono (le_max_left m n), mono (le_max_right m n)⟩
  suffices ∃ b : ℕ, x ^ p ^ b ∈ V n by
    obtain ⟨b, hb⟩ := this
    exact ⟨b, not_not.1 fun u => Set.disjoint_left.1 hn u hb⟩
  obtain ⟨k, hk⟩ : IsNilpotent (s x - 1) := hx.imp fun k hk => Subtype.val_injective (by simpa [s] using hk)
  refine ⟨n + k, (hV _ _).2 ?_⟩
  let I : Ideal (Polynomial ℤ) := Ideal.span {(p : Polynomial ℤ)} ⊔ Ideal.span {Polynomial.X}
  have e : ((1 : Polynomial ℤ) + Polynomial.X) ^ p ^ (n + k) - 1 ^ p ^ (n + k) ∈ I ^ (n + k + 1) :=
    SModEq.sub_mem.1 (SModEq.pow_pow_add_one (le_sup_left (a := Ideal.span {(p : Polynomial ℤ)}) (Ideal.mem_span_singleton_self _))
      (SModEq.sub_mem.2 (by simpa using Submodule.mem_sup_right (Ideal.mem_span_singleton_self Polynomial.X))) _)
  obtain ⟨a, ha, b, hb, ab⟩ := Submodule.mem_sup.1
    ((Ideal.pow_le_pow_right (n + k).le_succ).trans Ideal.sup_pow_add_le_pow_sup_pow e)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha hb
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  replace ab := congrArg (Polynomial.aeval (R := ℤ) (s x - 1)) ab
  simp only [map_add, map_mul, map_pow, map_natCast, map_sub, map_one, one_pow, Polynomial.aeval_X, hk, zero_mul, add_zero,
    add_sub_cancel] at ab
  rw [map_pow, ← ab, ← Nat.cast_pow, ← nsmul_eq_mul]
  exact pow_smul_mem_fil hp n _

theorem virtProP_iInf {R : ℕ → Type} [∀ k, CommRing (R k)] [∀ k, Algebra A (R k)] (ρ : ∀ k, MatRep G ι (R k))
    (hρ : ∀ k, (ρ k).Cont A) (hp : (p : A) ∈ maximalIdeal A) (f : ∀ k, R (k + 1) →+* R k)
    (e : ∀ k g, (ρ (k + 1) g).map (f k) = ρ k g) (nil : ∀ k g, (ρ k g = 1) → IsNilpotent (ρ (k + 1) g - 1)) :
    QuotientIsVirtuallyProP p (⨅ k, MonoidHom.ker (ρ k)) := by
  obtain ⟨N, hN, h0⟩ := (hρ 0).virtProP hp
  have mono : Antitone fun k => MonoidHom.ker (ρ k) := antitone_nat_of_succ_le fun k g (hg : ρ (k + 1) g = 1) => by
    show ρ k g = 1
    rw [← e, hg]; simp
  have step : ∀ k (U : OpenNormalSubgroup G), MonoidHom.ker (ρ k) ≤ U.toSubgroup → ∀ g ∈ N, ∃ b : ℕ, g ^ p ^ b ∈ U := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro U hU g hg
      obtain ⟨b, hb⟩ := ih ⟨⟨MonoidHom.ker (ρ k) ⊔ U.toSubgroup, Subgroup.isOpen_mono le_sup_right U.isOpen⟩,
        Subgroup.sup_normal _ _⟩ le_sup_left g hg
      obtain ⟨x, hx, u, hu, xu⟩ := Subgroup.mem_sup_of_normal_left.1 hb
      obtain ⟨c, hc⟩ := exists_pow_mem (hρ (k + 1)) hp (nil k x hx) hU
      refine ⟨b + c, (QuotientGroup.eq_one_iff (N := U.toSubgroup) _).1 ?_⟩
      rw [pow_add, pow_mul, ← xu, QuotientGroup.mk_pow, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff u).2 hu, mul_one,
        ← QuotientGroup.mk_pow]
      exact (QuotientGroup.eq_one_iff _).2 hc
  refine ⟨N, (iInf_le _ 0).trans hN, fun U hU g hg => ?_⟩
  obtain ⟨k, hk⟩ := (U.isOpen.isClosed_compl.isCompact).elim_directed_family_closed
    (fun k => (MonoidHom.ker (ρ k) : Set G)) (fun k => (hρ k).isClosed_ker')
    (Set.disjoint_left.2 fun g a b => a (hU (Subgroup.mem_iInf.2 fun k => Set.mem_iInter.1 b k)))
    fun m n => ⟨max m n, mono (le_max_left m n), mono (le_max_right m n)⟩
  exact step k U (fun g h => not_not.1 fun u => Set.disjoint_left.1 hk u h) g hg

end ArtinAllFields.EisensteinLadder.DeterminantLimits
