import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.SelmerRankBound.ColumnSplitting
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.YCone
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Module Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}
  {A k : Type} [CommRing A] [IsCNL A] [Field k] [Algebra A k]

theorem finite_H1 {ι : Type} [Fintype ι] [DecidableEq ι] {M : MatRep F.G ι k} (hM : M.IsRep A S.set) :
    FiniteDimensional k (M.H1 A S.set (S.set \ E.P) k) := by
  obtain ⟨m, D, u, -, P, -⟩ := hM.exists_square (IsBalanced.xi F.le S.isLevel)
  have B := P k
  let f : LinearMap.ker (matVecLin k D) →ₗ[k] M.H1 A S.set (S.set \ E.P) k :=
    { toFun := fun x => ⟨fun t => mvec (u t) x.1, B.mapsTo (LinearMap.mem_ker.1 x.2)⟩
      map_add' := fun x y => Subtype.ext (funext fun t => (matVecLin k (u t)).map_add x.1 y.1)
      map_smul' := fun c x => Subtype.ext (funext fun t => (matVecLin k (u t)).map_smul c x.1) }
  refine Module.Finite.of_surjective f fun y => ?_
  obtain ⟨x, hx, e⟩ := B.surjOn y.2
  exact ⟨⟨x, LinearMap.mem_ker.2 hx⟩, Subtype.ext e⟩

theorem selmerCorank_triangular {N : ℕ} {M : MatRep F.G (Fin N) k} (hM : M.IsRep A S.set) (ρ : Fin N → MatRep F.G Unit k)
    (hρ : ∀ i, (ρ i).IsRep A S.set) (hd : ∀ i g, ρ i g () () = M g i i) (ht : ∀ g i l, l < i → M g i l = 0) :
    selmerCorank A S M ≤ ∑ i, selmerCorank A S (ρ i) := by
  set H := M.H1 A S.set (S.set \ E.P) k
  have := finite_H1 hM
  let W (m : ℕ) : Submodule k H :=
    { carrier := {b | ∀ t i, m ≤ i.1 → b.1 t i = 0}
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun {a c} ha hc t i hi => by simp [ha t i hi, hc t i hi]
      smul_mem' := fun r c hc t i hi => by simp [hc t i hi] }
  have step (i : Fin N) : finrank k (W (i.1 + 1)) ≤ finrank k (W i.1) + selmerCorank A S (ρ i) := by
    have := finite_H1 (hρ i)
    have mem (b : W (i.1 + 1)) : (fun t (_ : Unit) => b.1.1 t i) ∈ (ρ i).H1 A S.set (S.set \ E.P) k := by
      obtain ⟨⟨b, hb⟩, hw⟩ := b
      have hb' : IsSymbol A (M.tensor k) _ _ b := hb
      refine ⟨fun z z' h => funext fun _ => congrFun (hb'.zero z z' h) i,
        fun z h z' h' z'' h'' => funext fun _ => congrFun (hb'.add z h z' h' z'' h'') i, fun g z z' => funext fun u => ?_,
        fun z h g hg => funext fun _ => congrFun (hb'.unr z h g hg) i, fun z h => ?_⟩
      · show b (g • z, g • z') i = _
        rw [hb'.equiv]
        simp only [MatRep.tensor_apply, matVec_eq_mulVec, mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton]
        rw [show u = () from rfl, show (default : Unit) = () from rfl, hd]
        refine Finset.sum_eq_single i (fun l _ hl => ?_) (by simp)
        rcases lt_or_gt_of_ne hl with h | h
        · rw [ht g i l h, zero_mul]
        · rw [show b (z, z') l = 0 from hw (z, z') l (Nat.succ_le_of_lt h), mul_zero]
      · exact (hb'.cont z h).map (LinearMap.pi fun _ : Unit => (LinearMap.proj i : (Fin N → k) →ₗ[A] k))
    let f : W (i.1 + 1) →ₗ[k] (ρ i).H1 A S.set (S.set \ E.P) k :=
      { toFun := fun b => ⟨_, mem b⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hk : finrank k (LinearMap.ker f) ≤ finrank k (W i.1) := by
      let g : LinearMap.ker f →ₗ[k] W i.1 :=
        { toFun := fun b => ⟨b.1.1, fun t l hl => by
            rcases hl.eq_or_lt with h | h
            · rw [← Fin.ext h]
              exact congrFun (congrFun (congrArg Subtype.val (LinearMap.mem_ker.1 b.2)) t) ()
            · exact b.1.2 t l h⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact LinearMap.finrank_le_finrank_of_injective (f := g) fun a c e =>
        Subtype.ext (Subtype.ext (congrArg (fun x : W i.1 => x.1) e))
    rw [← f.finrank_range_add_finrank_ker, add_comm]
    exact add_le_add hk (Submodule.finrank_le _)
  have ind (m : ℕ) (hm : m ≤ N) : finrank k (W m) ≤ ∑ i : Fin m, selmerCorank A S (ρ (i.castLE hm)) := by
    induction m with
    | zero =>
      have : W 0 = ⊥ := eq_bot_iff.2 fun b hb =>
        (Submodule.mem_bot k).2 (Subtype.ext (funext fun t => funext fun i => hb t i (Nat.zero_le _)))
      simp [this]
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      exact (step ⟨m, hm⟩).trans (add_le_add_left (ih (Nat.le_of_succ_le hm)) _)
  have top : W N = ⊤ := eq_top_iff.2 fun b _ t i hi => absurd i.2 (not_lt.2 hi)
  have := ind N le_rfl
  rw [top, finrank_top] at this
  exact this

variable {z : Point (Y (n + 1) b S)}

theorem quot_le {M : MatRep F.G (Fin (n + 1)) z.k} (hM : ⇑M = z.pt.quot) (h0 : I0 _ b S ≤ z.ker) (hS : S.IsDeep)
    (hd : ∀ w ∈ S.primes, Deep w → (M (frob w) - 1).det ≠ 0) :
    selmerCorank (Y (n + 1) b S) S M ≤ ∑ i : Fin (n + 1), z.corank i.castSucc (.last _) := by
  have ht (j) : z.pt.t j = 0 := (Point.mem_ker z).1 (h0 (Ideal.subset_span (.inr ⟨j, rfl⟩)))
  have hP := z.isPt
  have hinv := chi_inv (ht _) hP.one hP.mul
  have hentry (g : F.G) (i l : Fin (n + 1)) : M g i l =
      z.pt.χ (.last _) g⁻¹ * (wt (Fin.init z.pt.t) i l * (z.pt.x g).y i.castSucc l.castSucc) := by
    rw [hM]; rfl
  have hlow (g : F.G) (i l : Fin (n + 1)) (h : l < i) : M g i l = 0 := by
    rw [hentry, show wt (Fin.init z.pt.t) i l = 0 from Finset.prod_eq_zero
      (Finset.mem_univ (⟨l.1, by omega⟩ : Fin n)) (by rw [if_pos (by exact ⟨le_rfl, h⟩)]; exact ht _), zero_mul, mul_zero]
  have hdiag (g : F.G) (i : Fin (n + 1)) : M g i i = z.pt.ratio i.castSucc (.last _) g := by
    rw [hentry, wt_self, one_mul, mul_comm]; rfl
  have rep : M.IsRep (Y (n + 1) b S) S.set := by
    refine ⟨(isLocPt_universalPoint (n + 1) b S).p_mem, fun i l => ?_, fun g hg => ?_⟩
    · simp only [hentry]
      exact ((hP.cont_y _ _).comp continuous_inv).mul ((IsCont.const _).mul (hP.cont_y _ _))
    · have e : z.pt.x g = 1 := hP.unr g hg
      have := hinv g
      rw [show z.pt.χ (.last _) g = 1 by simp [GPt.χ, e], mul_one] at this
      rw [hM]
      simp [GPt.quot, e, this, submatrix_one _ (Fin.castSucc_injective _)]
  choose ρ hρ hr using fun i : Fin (n + 1) => exists_ratioRep h0 i.castSucc (Fin.last (n + 1))
  refine (selmerCorank_triangular rep ρ hρ (fun i g => by rw [hr, hdiag]) hlow).trans (Finset.sum_le_sum fun i _ => le_of_eq ?_)
  refine (corank_eq_selmerCorank h0 hS (Fin.castSucc_lt_last i) (fun w hw hw' e => hd w hw hw' ?_) (ρ i) (hr i)).symm
  rw [det_of_isUpperTriangular]
  · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Matrix.sub_apply, hdiag, GPt.ratio, e, mul_comm, hinv, one_apply_eq, sub_self]
  · intro a c h
    rw [Matrix.sub_apply, hlow (frob w) a c h, one_apply_ne (ne_of_gt (show c < a from h)), sub_self]

end ArtinAllFieldsProofs.YCone
