import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Models.TransferToAllCoefficients
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Charpoly
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Shapiro
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs

open Matrix Polynomial

namespace ArtinSoluble.Selmer
open Net

variable {A R G α ι σ τ m : Type} [CommRing A] [CommRing R] [Algebra A R] [Group G] [Fintype ι] [DecidableEq ι]
  [Fintype σ] [Fintype τ] [Fintype m] [DecidableEq m] {κ : σ → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

section
variable [DecidableEq σ]

def directSum₂ (r : ∀ i, MatRep G (κ i) R) : MatRep G (Σ i, κ i) R :=
  (blockDiagonal'RingHom κ R).toMonoidHom.comp (MonoidHom.pi r)

theorem directSum_apply_eq_blockDiagonal (r : ∀ i, MatRep G (κ i) R) (g : G) : directSum₂ r g = blockDiagonal' fun i => r i g := rfl

theorem alg_single (ρ : MatRep G ι R) (g : G) (n : ℤ) : ρ.alg (MonoidAlgebra.single g n) = (n : R) • ρ g := by
  rw [Int.cast_smul_eq_zsmul]; exact MonoidAlgebra.lift_single _ _ _

theorem det_block_prod {ρ : MatRep G ι R} {r : ∀ i, MatRep G (κ i) R}
    (h : ∀ g, (ρ g).charpolyRev = ∏ i, (r i g).charpolyRev) (D : Matrix m m (MonoidAlgebra ℤ G)) :
    (ρ.block D).det = ∏ i, ((r i).block D).det := by
  nontriviality R
  simp only [← charpolyRev_blockDiagonal', ← directSum_apply_eq_blockDiagonal] at h
  have h1 : ∀ (n : Type) [Fintype n] [DecidableEq n], ((1 : Matrix n n R).charpolyRev.comp (1 - X)).natDegree =
      Fintype.card n := fun n _ _ => by rw [← diagonal_one, charpolyRev_diagonal]; simp
  let e : (Σ i, κ i) ≃ ι := Fintype.equivOfCardEq (by rw [← h1, ← h1, ← ρ.map_one, h, map_one])
  let f : MonoidAlgebra ℤ G →+* Matrix ι ι R :=
    (reindexAlgEquiv R R e).toRingHom.comp ((blockDiagonal'RingHom κ R).comp (RingHom.pi fun i => (r i).alg))
  have hf : ∀ x, f x = reindex e e (blockDiagonal' fun i => (r i).alg x) := fun _ => rfl
  refine ((Amitsur.compare ρ.alg f fun y => ?_).2 D).trans ?_
  · induction y using MonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single g n =>
      refine AddSubmonoid.subset_closure (?_ : _ = _)
      rw [← reverse_charpoly (f _), hf, charpoly_reindex, reverse_charpoly]
      simp only [alg_single]
      rw [Amitsur.charpolyRev_smul, h, ← Amitsur.charpolyRev_smul, directSum_apply_eq_blockDiagonal, ← blockDiagonal'_smul]; rfl
  · let e' : (Σ i, m × κ i) ≃ m × Σ i, κ i :=
      ⟨fun x => (x.2.1, ⟨x.1, x.2.2⟩), fun x => ⟨x.2.1, x.1, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [← det_blockDiagonal', ← det_submatrix_equiv_self (e'.trans ((Equiv.refl m).prodCongr e))]
    congr 1; ext ⟨i, a⟩ ⟨j, b⟩
    by_cases h : i = j
    · subst h; simp [e', hf, MatRep.block]
    · simp [e', hf, blockDiagonal'_apply, h]

end

theorem isCont_of_tends {X : Type} [AddCommGroup X] [Module A X] {l : Filter α} {f : Option α → X}
    (h : Tends A l (f ∘ some) (f none)) {N : Submodule A X} (hN : N.FG) (hf : ∀ a, f (some a) ∈ N) :
    letI := nhdsAdjoint none (l.map some); IsCont A f := by
  obtain ⟨P, hP, h⟩ := h
  refine ⟨P ⊔ (N ⊔ A ∙ f none), hP.sup (hN.sup (Submodule.fg_span_singleton _)), ?_, fun n => ?_⟩ <;> rintro (_ | a)
  · exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · exact Submodule.mem_sup_right (Submodule.mem_sup_left (hf a))
  · rw [nhds_nhdsAdjoint_same, Filter.eventually_sup, Filter.eventually_map]
    exact ⟨by simp, (h n).mono fun a ha => Submodule.smul_mono le_rfl le_sup_left ha⟩
  · rw [nhds_nhdsAdjoint_of_ne _ (by simp)]; simp

variable {p : ℕ} [Fact p.Prime] [CA.IsCNL A] {E : ImagQuad p} {K L : LimitField p} {S Z : Set (Place p)}
  {ρ : MatRep K.toSubgroup ι R}

theorem isCont_det_block (hρ : ρ.IsRep A S) (l : Ultrafilter α) (D : α → Matrix m m (MonoidAlgebra ℤ K.toSubgroup)) :
    letI := nhdsAdjoint none ((l : Filter α).map some)
    IsCont A fun a : Option α => (a.elim (ρ.limMat A l D) fun a => ρ.block (D a)).det := by
  let _ := nhdsAdjoint none ((l : Filter α).map some)
  obtain ⟨N, hN, hm, -⟩ := hρ.cont.isCont
  have hx : ∀ x, ρ.alg x ∈ N := fun x => by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simpa using add_mem ha hb
    | single g n => rw [alg_single, Int.cast_smul_eq_zsmul]; exact zsmul_mem (hm g) n
  refine .det fun i j => (IsCont.map (isCont_of_tends
    (f := fun a => a.elim (ρ.lim A l fun a => D a i.1 j.1) fun a => ρ.alg (D a i.1 j.1))
    (hρ.cont.tends_lim hρ.p_mem l _) hN fun a => hx _) (entryLinearMap A R i.2 j.2)).congr ?_
  rintro (_ | a) <;> rfl

theorem selIdeal_prodRev (hZ : IsBalanced E K S Z) (hρ : ρ.IsRep A S) {r : ∀ i, MatRep K.toSubgroup (κ i) R}
    (hr : ∀ i, (r i).IsRep A S) (h : ∀ g, (ρ g).charpolyRev = ∏ i, (r i g).charpolyRev) :
    ρ.selmerDetIdeal A S Z = ∏ i, (r i).selmerDetIdeal A S Z := by
  classical
  have hc : (directSum₂ r).Cont A := fun ⟨i, a⟩ ⟨j, b⟩ => by
    by_cases h : i = j
    · subst h; simpa [directSum_apply_eq_blockDiagonal] using (hr i).cont a b
    · simpa [directSum_apply_eq_blockDiagonal, blockDiagonal'_apply, h] using IsCont.const _
  have hk : ∀ g, directSum₂ r g = 1 ↔ ∀ i, r i g = 1 := fun g => by
    rw [directSum_apply_eq_blockDiagonal, ← blockDiagonal'_one, blockDiagonal'_inj, funext_iff]; rfl
  obtain ⟨n, D, u, hD⟩ := hZ.exists_model ((hρ.cont.virtProP hρ.p_mem).inf (hc.virtProP hρ.p_mem)
    (hρ.cont.isCont.isClosed_eq (.const 1)) (hc.isCont.isClosed_eq (.const 1)))
    fun g hg => ⟨hρ.unr g hg, (hk g).2 fun i => (hr i).unr g hg⟩
  rw [hZ.selIdeal_eq_lim hD hρ inf_le_left,
    Finset.prod_congr rfl fun i _ => hZ.selIdeal_eq_lim hD (hr i) fun g hg => (hk g).1 hg.2 i, Ideal.prod_span_singleton]
  generalize stages (MonoidHom.ker ρ ⊓ MonoidHom.ker (directSum₂ r)) = l
  let _ := nhdsAdjoint none (Filter.map some l.toFilter)
  have := ((isCont_det_block hρ l D).isClosed_eq (.prod Finset.univ fun i _ => isCont_det_block (hr i) l D)).mem_of_tendsto
    (f := some) (b := l.toFilter) (x := none) (by rw [nhds_nhdsAdjoint_same]; exact le_sup_right (α := Filter _))
    (.of_forall fun a => det_block_prod h (D a))
  exact congrArg (fun x => Ideal.span {x}) this

theorem selIdeal_res_of [DecidableEq σ] (hZ : IsBalanced E K S Z) {t : σ → 𝔾 p} (ht : IsCosetReps K.toSubgroup L t)
    (hu : UnramOutside K L S) (hρ : ρ.IsRep A S) (η : τ → K.toSubgroup →* Rˣ)
    (hη : ∀ i (g : K.toSubgroup), ↑g ∈ L → η i g = 1) (h : ∀ g, (perm R ht g).charpolyRev = ∏ k, (1 - X * C (η k g : R))) :
    (ρ.res ht.le).selmerDetIdeal A S Z = ∏ i, (ρ.twist (η i)).selmerDetIdeal A S Z := by
  rw [← selIdeal_induce' ht hZ.level.stable hZ.stable hu]
  refine selIdeal_prodRev hZ (isRep_induce' ht hZ.level.stable hu (hρ.res _)) (fun i => hρ.twist ?_
    fun g ⟨w, hw, hg⟩ => hη i g (hu w hw ⟨hg, g.2⟩)) fun g => charpolyRev_induce_res ht ρ g _ (h g)
  refine .of_isLocallyConstant ((IsLocallyConstant.iff_exists_open _).2 fun g =>
    ⟨(fun x : K.toSubgroup => ((g⁻¹ * x : K.toSubgroup) : 𝔾 p)) ⁻¹' L, L.isOpen.preimage (by fun_prop), by simp, fun x hx => ?_⟩)
  have := hη i _ hx
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  rw [this]

end ArtinSoluble.Selmer
