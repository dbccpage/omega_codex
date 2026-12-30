import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks.Characters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Sections
import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.Demushkin
open Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.CrystallineBlocks
open Blk Chars

theorem exists_det {C J : Type} [Field C] {n : ℕ} {f : Fin n → J → C} (h : LinearIndependent C f) :
    ∃ g : Fin n → J, (Matrix.of fun k l => f k (g l)).det ≠ 0 := by
  obtain ⟨g, -, k⟩ := Demushkin.exists_points (fun j => LinearMap.proj j ∘ₗ Fintype.linearCombination C f)
    (fun c e => funext (Fintype.linearIndependent_iff.1 h c (funext e))) (Module.finrank_fin_fun C)
  refine ⟨g, fun e => ?_⟩
  obtain ⟨c, ne, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 e
  exact ne (k c fun l => (Finset.sum_apply (g l) .univ fun k => c k • f k).trans (congrFun e l))

variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  (F : S.Frames) {χ χ₀ : S.X} {b : S.β} {P : BallNeighbourhood χ₀}

theorem red_smul {Γ : Type} (a : A) (w : Γ → A) : red C (a • w) = IsJet.r (C := C) a • red C w := by ext; simp

theorem sec_hi (k : χ₀ ∈ S.clean) {s : ∀ χ, S.Block b χ} (h : IsSec (monomials S.G C) P.U s) :
    P.Sec (F.blocks.hi b) fun χ => rep b χ ((F.F b.1).shift (S.shift b χ) (s χ)) :=
  ⟨(sec_rep k (h.shift (F.F b.1) (S.shift b))).1, (Site.eventually_clean k P).mono fun _ k =>
    (hi_eq F k).ge (Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _))⟩

theorem flat (k : χ ∈ S.clean) (h : S.Flat b χ) : S.Z b χ ≤ F.blocks.hi b χ := fun _ m =>
  (hi_eq F k).ge ⟨_, (shift_bijective F h).2 _, rep_cls k m⟩

theorem exists_dual {Γ : Type} {n : ℕ} {Z} {w : Fin n → S.X → Γ → A} (h : ∀ k, P.Sec Z (w k)) (i : LinearIndependent C fun k => red C (w k χ₀)) :
    ∃ (w : Fin n → _) (g : Fin n → Γ), (∀ k, P.Sec Z (w k)) ∧ ∀ᶠ χ in P.ballZariskiNhds, ∀ l k, IsJet.r (C := C) (w k χ (g l)) = if l = k then 1 else 0 := by
  obtain ⟨g, ne⟩ := exists_det i
  let M : Matrix _ _ (P.regularFunctions₂ C) := .of fun k l => ⟨_, Site.reg_red (h k) (g l)⟩
  let e χ := (Pi.evalRingHom _ χ).comp (P.regularFunctions₂ C).subtype
  have r f : P.Reg (e · f) := f.2
  replace ne : e χ₀ M.det ≠ 0 := by rw [RingHom.map_det]; exact ne
  refine ⟨_, g, fun k => (BallNeighbourhood.Sec.sum .univ fun l _ => (h l).smul (r (M.adjugate k l))).smul ((r _).inv ne), ((r _).ne ne).mono fun χ z l k => ?_⟩
  have q j : IsJet.r (C := C) (w j χ (g l)) = e χ (M j l) := rfl
  simp only [Pi.smul_apply, Finset.sum_apply, map_smul, map_sum, smul_eq_mul, q]
  simp only [← map_mul, ← map_sum, ← Matrix.mul_apply, M.adjugate_mul]
  rcases eq_or_ne l k with rfl | d
  exacts [by simpa using inv_mul_cancel₀ z, by simp [d, d.symm]]

theorem rank {i j} (h : S.Special i χ₀) (up : j ∈ S.up) (ne : j ≠ i) (P : BallNeighbourhood χ₀) : ∃ (w : Fin (S.a S.v) → _) (g : Fin (S.a S.v) → S.H S.v),
    (∀ k, P.Sec (F.blocks.hi (S.v, j)) (w k)) ∧ ∀ᶠ χ in P.ballZariskiNhds, ∀ l k, IsJet.r (C := C) (w k χ (g l)) = if l = k then 1 else 0 := by
  classical
  obtain ⟨s, le, -⟩ := S.opposite i h.up j up ne
  have o := off_special h ne (S.shift (S.v, j) χ₀)
  have l := lin_r p C A
  have ex (η : (S.K S.v)ˣ →ₜ* Aˣ) : ∃ γ, Spec (IsJet.r (C := C) (A := A) : A →+* C) η γ := ⟨_, (hom_r S).spec _⟩
  obtain ⟨γ, sp⟩ := ex (S.gal (S.v, j) χ₀)
  obtain ⟨δ, sp'⟩ := ex (twist (S.δ (S.v, j)) (onUnits (S.π S.v)) χ₀)
  have e := BlockBundleRank.shift_map (S.shift (S.v, j) χ₀) sp sp' l
  have := (o.map sp' l).2.finite S.odd
  have ker : LinearMap.ker ((F.F S.v).shift e) ≤ .span C ((cmType (S.K S.v) !s).image ((F.F S.v).exp δ)) := by
    rw [(F.F S.v).ker_shift S.odd e fun _ _ _ => (eq_or_ne _ _).imp_right Ne.isUnit, Finset.coe_image]
    refine Submodule.span_mono (Set.image_mono fun σ m => Finset.mem_filter.2 ⟨by simp, Bool.eq_not.2 fun z => m.2 ?_⟩)
    refine (BlockBundleRank.pos_iff (n := 1 - S.wt (S.v, i) s + S.wt (S.v, j) s) ?_).2 (by omega)
    rw [sp.wt_eq l, wt_gal (S.v, j)]; simp [h.w_eq, z]
  replace ker := (Submodule.finrank_mono ker).trans ((finrank_span_finset_le_card _).trans (Finset.card_image_le.trans_eq (card_cmType _ _)))
  have tot := ((F.F S.v).shift e).finrank_range_add_finrank_ker.trans ((BlockBundleRank.finrank_off S.odd (o.map sp' l)).trans (BlockBundleRank.card_emb.trans (S.degree S.v)))
  obtain ⟨v, ind⟩ := exists_linearIndependent_of_le_finrank (R := C) (M := LinearMap.range ((F.F S.v).shift e)) (n := S.a S.v) (by omega)
  have : RingHomSurjective (IsJet.r (C := C) (A := A) : A →+* C) := ⟨fun c => ⟨_, AlgHom.commutes _ c⟩⟩
  have this k : ∃ t : ∀ χ, S.Block (S.v, j) χ, IsSec (monomials S.G C) P.U t ∧ sp.map ((F.F S.v).shift (S.shift (S.v, j) χ₀) (t χ₀)) = v k := by
    obtain ⟨y, q⟩ := (v k).2
    obtain ⟨x, rfl⟩ : y ∈ LinearMap.range sp'.map := Submodule.span_le.2 le_rfl ((sp'.span_eq_top S.odd l (o.map sp' l).2).ge trivial)
    obtain ⟨t, a, rfl⟩ := (isFam_twist P.aff _ _).exists_sec S.odd P.mem o.2 x
    exact ⟨t, a, (Frame.map_shift _ sp sp' l _ e _).trans q⟩
  choose t ht q using this
  refine exists_dual (fun k => sec_hi F h.clean (ht k)) (Fintype.linearIndependent_iff.2 fun c z => Fintype.linearIndependent_iff.1 ind c ?_)
  have key (x) (z : red C (rep (S.v, j) χ₀ x) = 0) : sp.map x = 0 := by
    rw [← cls_rep h.clean x]
    refine ((isGal (S.v, j) χ₀).map_cls sp ⟨_, rep_mem x⟩).trans (.trans (congrArg (Blk.cls _) ?_) cls_zero)
    funext g _; exact (congrArg _ (congrFun z _)).trans (map_zero _)
  have := key (∑ k, algebraMap C A (c k) • (F.F S.v).shift (S.shift (S.v, j) χ₀) (t k χ₀)) (by
    simp only [map_sum, LinearMap.map_smul, red_smul, AlgHom.commutes]; exact z)
  exact Subtype.ext (by simpa [q] using this)

end ArtinSoluble.L.Crys.CrystallineBlocks
