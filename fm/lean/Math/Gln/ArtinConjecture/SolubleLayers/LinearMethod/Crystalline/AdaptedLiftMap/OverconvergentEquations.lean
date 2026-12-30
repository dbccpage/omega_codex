import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.AdaptedLiftMap.GeneralTwist
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.AdaptedLiftMap.CocycleMatrix
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.AdaptedLiftMap.OverconvergentCocycles
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.AdaptedLiftMap.Lattice
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Boundary
open Filter Topology
open scoped Matrix
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.CrystallineNaturality
open Blk
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {L : Lift p A ν} (h : L.Adapted S) (F : S.Frames) (W : Witt p C) {N : S.Comp L.U}

variable (S) in
def overconvergentFunctions : Subring (S.X → A) where
  carrier := {f | S.Over W.ι f}
  mul_mem' := Site.Over.mul
  one_mem' := Site.Over.const 1
  add_mem' := Site.Over.add
  zero_mem' := Site.Over.const 0
  neg_mem' h := ((Site.Over.const (-1)).mul h).congr (.of_forall fun _ => neg_one_mul _)

theorem over_val {u} (m : u ∈ S.E.valAlg C W.ι) (a : A) : S.Over W.ι fun χ => (u χ : C) • a := fun μ =>
  ⟨_, mul_mem m (Subalgebra.algebraMap_mem _ (μ a)), .of_forall fun _ => μ.map_smul _ _⟩

theorem over_char (g : S.G) (a : A) : S.Over W.ι fun χ => (χ g : C) • a :=
  (over_val W (Algebra.subset_adjoin ⟨_, 1, Bdry.isOver_algebraMap (Iwasawa.of W.Λ g), rfl⟩) a).congr
    ((S.E.val_algebraMap W.point).mono fun χ e => by simp only [one_mul, e]; rw [ev_of]; rfl)

theorem exists_unr : ∃ j : Unr p →+* W.Λ, ∀ a, W.ι (j a) = algebraMap _ C a := by
  have := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  have inj : Function.Injective W.ι := (RingHom.injective_iff_ker_eq_bot _).2 <| by_contra fun ne => NeZero.ne (p : C) <| (map_natCast W.ι p).symm.trans <|
    (IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime W.ι).isMaximal ne)).ge (PComplete.mem_maximalIdeal p W.Λ)
  choose j e using show ∀ a : Unr p, ∃ b, W.ι b = algebraMap _ C a from fun a => W.unr a a.2
  exact ⟨⟨⟨⟨j, inj (by simp [e])⟩, fun _ _ => inj (by simp [e])⟩, inj (by simp [e]), fun _ _ => inj (by simp [e])⟩, e⟩

theorem exists_over (t : Bool) : ∃ (d : ℕ) (z : S.X → Fin d → S.H S.v → ν → A),
    (∀ k w i, (fun χ => rows (rU h (S.π S.v) χ) (z χ) k (weilToGalois w, i)) ∈ overconvergentFunctions S W) ∧
    ∀ᶠ χ in S.E.near C, (∀ k, z χ k ∈ cocycles (rU h (S.π S.v) χ)) ∧
      Submodule.span A (.range fun k => ofGal _ (z χ k)) = pos (wU h (S.π S.v) χ) (StrictBoundaryNorm.ctr (χ.comp (onUnits (S.π S.v)))) t := by
  obtain ⟨m, V, Y, surj, comm⟩ : ∃ (m : ℕ) (V : S.H S.v →ₜ* Matrix (Fin m) (Fin m) ℤ_[p]) (Y : Matrix ν (Fin m) A),
      Function.Surjective Y.mulVec ∧ ∀ g, liftMatrixRep h g * Y = Y * (V g).map (zp p A) := by
    let _ : NormedAlgebra ℚ_[p] A := { ((algebraMap C A).comp ((algebraMap (PadicAlgCl p) C).comp (algebraMap ℚ_[p] _))).toAlgebra with
      norm_smul_le a x := norm_mul_le_of_le (((norm_algebraMap' A _).trans (norm_algebraMap' C _)).trans (norm_algebraMap' (PadicAlgCl p) a)).le le_rfl }
    obtain ⟨B, fin, sub⟩ := h.algebraic
    have : CompactSpace (S.H S.v) := isCompact_iff_compactSpace.1 (S.K S.v).fixingSubgroup_isClosed.isCompact
    have : FiniteDimensional ℚ_[p] B.toSubmodule := fin
    rw [show ⇑(zp p A) = fun a : ℤ_[p] => algebraMap ℚ_[p] A a from funext fun a => IsScalarTower.algebraMap_apply (PadicAlgCl p) C A _]
    exact exists_lattice (liftMatrixRep h) B.toSubmodule fun g i j => sub ⟨g, i, j, rfl⟩
  obtain ⟨j, hj⟩ := exists_unr W
  obtain ⟨d, u, mem, ev⟩ := exists_classes S.odd (CrystallineBlocks.isLocal S.v) W.point j hj
    ⟨continuous_algebraMap C A, fun a => (IsScalarTower.algebraMap_apply (PadicAlgCl p) C A a.1).symm⟩ (liftMatrixRep h) V surj comm t
  obtain ⟨z, hz⟩ := ev.choice
  refine ⟨d, z, ?_, hz.mono fun χ k => ⟨k.1, k.2.1⟩⟩
  rintro (k | k) w i
  · refine (Site.Over.sum .univ fun l _ => over_val W (mem k w l) (Y i l)).congr (hz.mono fun χ e => Eq.trans ?_ (congrFun (e.2.2 k w) i).symm)
    exact Finset.sum_congr rfl fun l _ => (Algebra.smul_def _ _).trans (mul_comm _ _)
  · exact (overconvergentFunctions S W).sub_mem (over_char W _ (L.U (weilToGalois w) i k)) (Site.Over.const _)

theorem isCompl_not {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {ρ : ContinuousWeilRep K A ν} {s} (c : Cut ρ s) : ∀ t, IsCompl (pos ρ s t) (pos ρ s !t)
  | true => c.isCompl
  | false => c.isCompl.symm

include h

theorem span_mu (n : L.IsMap N) : ∀ᶠ χ in S.E.near C, ∃ B : ∀ j, Module.Basis (Emb p (S.K S.v)) A (H (S.gal (S.v, j) χ)),
    (∀ j, ⇑(B j) = (F.B S.v).h (S.gal (S.v, j) χ)) ∧
    ∀ (g : χ ∈ S.gen) t, Submodule.span A (.range fun x : ν × cmType (S.K S.v) t => mu h g x.1 (B x.1 x.2)) =
      pos (wU h (S.π S.v) χ) (StrictBoundaryNorm.ctr (χ.comp (onUnits (S.π S.v)))) t := by
  have sp := span_at (A := A) C S.odd (CrystallineBlocks.isLocal S.v) (F.B S.v).toBd₀
  filter_upwards [eventually_all.2 fun j => sp (S.δ (S.v, j)), eventually_all.2 fun j => sp (onUnits (S.ψ (S.v, j))),
    cut_at C S.odd (CrystallineBlocks.isLocal S.v) ((liftMatrixRep h).comp weilToGalois)] with χ a b c
  replace c := c (wU h (S.π S.v) χ) fun w => by rw [onUnits_recip]; rfl
  generalize StrictBoundaryNorm.ctr (χ.comp (onUnits (S.π S.v))) = s at a b c ⊢
  choose B hB using fun j => (F.B S.v).basis (δ := S.gal (S.v, j) χ) (b j).2.1
  refine ⟨B, hB, fun g t => ?_⟩
  have ps (j t) : ∀ x ∈ pos _ s t, (good g).mu h j x ∈ pos _ s t := ((good g).bij h j).2.forall.2 fun y m => by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 ((isCompl_not (a j).1 t).sup_eq_top.ge (Submodule.mem_top (x := y)))
    rw [map_add, Submodule.add_mem_iff_right _ ((lo h _ χ j).mul_pos hu)] at m
    rw [map_add, Submodule.disjoint_def.1 (isCompl_not (b j).1 t).disjoint _ m ((lo h _ χ j).mul_pos hv), add_zero, Good.mu_lo]
    exact (col h _ χ j).mul_pos hu
  replace ps (j t σ) (m : σ ∈ cmType (S.K S.v) t) : mu h g j (B j σ) ∈ pos _ s t :=
    ps j t _ (((b j).2.2 t).le (Submodule.subset_span ⟨σ, m, (congrFun (hB j) σ).symm⟩))
  refine eq_of_le_of_inf_le_of_le_sup (z := pos _ s !t) (Submodule.span_le.2 (Set.range_subset_iff.2 fun x => ps _ _ _ x.2.2))
    ((isCompl_not c t).inf_eq_bot.le.trans bot_le) fun x _ => ?_
  obtain ⟨z, m, rfl⟩ := exists_ofGal (rU_galK_eq_wU h _ χ) x
  obtain ⟨w, hw, e⟩ := m_surj h g N (nrm_mem m _) (nrm_base (isUnit_det h (good g).ne) z)
  rw [← ofGal_nrm (rU_galK_eq_wU h _ χ) m, ← e, m_cls h g n hw]
  refine sum_mem fun j _ => Submodule.mem_comap.1 (Submodule.span_le.2 (Set.range_subset_iff.2 fun σ => ?_) ((B j).mem_span _))
  by_cases k : σ ∈ cmType (S.K S.v) t
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨(j, ⟨σ, k⟩), rfl⟩)
  · exact Submodule.mem_sup_right (ps j _ σ (by simpa [cmType, Bool.eq_not] using k))

theorem equations (n : L.IsMap N) {χ} (g : χ ∈ S.gen) {ι κ s : Type} [DecidableEq ι] [Fintype κ] [Fintype s] {τ : Finset ι} {q : s → S.H S.v}
    (sep : ∀ ψ k : S.H S.v → C, (∀ g, ‖ψ g - 1‖ < 1) → Continuous k → (∀ g h, k (g * h) = k g + ψ g * k h) → (∀ i, k (q i) = 0) → ∀ g, k g = 0)
    (B : ∀ j, Module.Basis ι A (H (S.gal (S.v, j) χ))) {z : κ → S.H S.v → ν → A} (coc : ∀ k, z k ∈ cocycles (rU h (S.π S.v) χ))
    (span : Submodule.span A (.range fun k => ofGal _ (z k)) = .span A (.range fun x : ν × τ => mu h g x.1 (B x.1 x.2))) (i : ν) :
    let M (k : ν × τ ⊕ ν → κ ⊕ ν) := (rows (rU h (S.π S.v) χ) z).submatrix k id
    (∀ k y (w : S.V A), (∀ b, w b ∈ S.Z b χ) → (∀ j, w (S.v, j) ∈ (Submodule.span A (B j '' τ)).map (CrystallineBlocks.rep (S.v, j) χ)) →
      cramerResidual (M k) y (atV S (N.m χ w)).uncurry = 0) ∧
    (∀ k y w t, IsJet.r (C := C) (cramerResidual (M k) y w (t, i)) = cramerResidual ((M k).map (IsJet.r (C := C))) y (fun y => if y.2 = i then IsJet.r (w (y.1, i)) else 0) (t, i)) ∧
    ∀ c ∈ S.Z₀ (S.v, i) χ, (∀ k y t, cramerResidual ((M k).map (IsJet.r (C := C))) (Prod.map q id ∘ y) (fun y => if y.2 = i then c y.1 else 0) (q t, i) = 0) →
      c ∈ bar C ((Submodule.span A (B i '' τ)).map (CrystallineBlocks.rep (S.v, i) χ)) := by
  let r : A →+* C := IsJet.r (C := C) (A := A)
  have ex (j x) : ∃ e ∈ cocycles (rU h (S.π S.v) χ), ofGal _ e = mu h g j x ∧ ∀ t l, r (e t l) = if l = j then r (CrystallineBlocks.rep (S.v, j) χ x t) else 0 := by
    have m := Site.single_mem (CrystallineBlocks.rep_mem (b := (S.v, j)) x)
    refine ⟨_, m_mem h g N m, (m_cls h g n m).trans ((Fintype.sum_eq_single j fun l ne => ?_).trans ?_), fun t l => (congrFun (N.red_eq χ g _ m (S.v, l)) t).trans ?_⟩
    · rw [Pi.single_eq_of_ne (by simpa)]; exact map_zero (mu h g l ∘ₗ CrystallineBlocks.cohomologyClassLinearMap (S.v, l) χ)
    · rw [Pi.single_eq_same, CrystallineBlocks.cls_rep g.1]
    · obtain ne | rfl := ne_or_eq l j; exacts [by simp [ne], by simp [r]]
  choose e me ce re using ex
  have rr (t l j) : r (rU h (S.π S.v) χ t l j) = Matrix.diagonal (fun l => χ (S.π S.v t) * S.ψ₀ (S.v, l) t) l j := by
    simp [r, localTwistRep_apply, h.rep.red_eq, Matrix.diagonal_apply]
  obtain ⟨E, mE, e₁, e₂⟩ : ∃ E : Matrix (ν × τ ⊕ ν) (S.H S.v × ν) A, (∀ w, w ∈ Submodule.span A (.range E) ↔ w.curry ∈ cocycles (rU h (S.π S.v) χ) ∧
      ofGal _ w.curry ∈ Submodule.span A (.range fun x : ν × τ => mu h g x.1 (B x.1 x.2))) ∧
      (∀ j σ y, r (E (.inl (j, σ)) y) = if y.2 = j then r (CrystallineBlocks.rep (S.v, j) χ (B j σ) y.1) else 0) ∧
      ∀ j y, r (E (.inr j) y) = if y.2 = j then χ (S.π S.v y.1) * S.ψ₀ (S.v, j) y.1 - 1 else 0 :=
    ⟨rows (rU h (S.π S.v) χ) fun x => e x.1 (B x.1 x.2), fun w => by simp only [mem_rows (rU_galK_eq_wU h _ χ) fun _ => me _ _, ce], fun _ _ _ => re _ _ _ _,
      fun j y => by split_ifs with k <;> simp [rows, rr, k, Matrix.one_apply]⟩
  have vec (c j) (b : (c ᵥ* E.map r) (S.base S.v, j) = 0) : c (.inr j) = 0 ∧
      ∀ t, (c ᵥ* E.map r) (t, j) = r (CrystallineBlocks.rep (S.v, j) χ (∑ σ : τ, algebraMap C A (c (.inl (j, σ))) • B j σ) t) := by
    have k (t) : (c ᵥ* E.map r) (t, j) = r (CrystallineBlocks.rep (S.v, j) χ (∑ σ : τ, algebraMap C A (c (.inl (j, σ))) • B j σ) t) +
        c (.inr j) * (χ (S.π S.v t) * S.ψ₀ (S.v, j) t - 1) := by
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Fintype.sum_sum_type, Fintype.sum_prod_type_right, e₁, e₂, mul_ite, mul_zero,
        Fintype.sum_ite_eq, map_sum, LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul,
        show ∀ c, r (algebraMap C A c) = c from IsJet.r.commutes]
    rw [k, (CrystallineBlocks.rep_mem (b := (S.v, j)) _).2.1, map_zero, zero_add, mul_eq_zero_iff_right (sub_ne_zero.2 (base_ne g.1 j))] at b
    exact ⟨b, fun t => by rw [k, b, zero_mul, add_zero]⟩
  obtain ⟨a, b, c⟩ := cramerEquation_spec (E := E) r (rows (rU h (S.π S.v) χ) z) (Prod.map q id)
    (Z := (cocycles fun t => Matrix.diagonal fun l => χ (S.π S.v t) * S.ψ₀ (S.v, l) t).comap (LinearEquiv.curry C C _ _).toLinearMap)
    (Q := {y | y.2 = i}) (q := {x | x.elim Prod.fst id = i}) (by ext w; rw [mE, mem_rows (rU_galK_eq_wU h _ χ) coc, span])
    (fun c z => by
      ext (⟨j, σ⟩ | j)
      swap; exact (vec c j (congrFun z _)).1
      obtain ⟨d, t, x, e⟩ := exists_cl g (S.v, j)
      have zero (y) (k : ∀ t, (c ᵥ* E.map r) (t, j) = r (CrystallineBlocks.rep (S.v, j) χ y t)) : r ((B j).coord σ y) = 0 := by
        rw [← CrystallineBlocks.cls_rep (b := (S.v, j)) g.1 y, e _ (CrystallineBlocks.rep_mem y)]
        simp only [map_sum, LinearMap.map_smul, smul_eq_mul, map_mul, ← k, z, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      have := zero _ (vec c j (congrFun z _)).2
      rw [map_sum] at this
      simpa [Finsupp.single_apply, r] using this)
    (fun x => map_mem (CrystallineBlocks.hom_r S).cont rr ((mE _).1 (Submodule.subset_span ⟨x, rfl⟩)).1)
    (fun c m z => funext fun ⟨t, j⟩ => sep (fun t => χ (S.π S.v t) * S.ψ₀ (S.v, j) t) (fun t => c (t, j))
      (fun t => let ⟨η, e⟩ := S.toral (S.v, j); by rw [Site.ψ₀, e]; exact Chars.norm_sub_one_lt (χ * η) _) ((continuous_apply j).comp m.1)
      (fun a b => (congrFun (m.2 a b) j).trans (congrArg (c (a, j) + ·) (Matrix.mulVec_diagonal _ _ j))) (fun t => congrFun z (t, j)) t)
    (by rintro (⟨j, σ⟩ | j) y ne <;> simp only [e₁, e₂] at ne <;> cases (ite_ne_right_iff.1 ne).1 <;> rfl)
  refine ⟨fun k y w hw m => a k y _ ((mE _).2 ⟨m_mem h g N hw, ?_⟩), fun k y w t => (b k y w (t, i) rfl).trans ?_, fun k m z => ?_⟩
  · rw [Function.curry_uncurry, m_cls h g n hw]
    refine sum_mem fun j _ => ?_
    obtain ⟨x, m, e⟩ := m j
    rw [← e, CrystallineBlocks.cls_rep g.1]
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (mu h g j) m)
    rintro _ ⟨_, ⟨σ, m, rfl⟩, rfl⟩
    exact ⟨(j, ⟨σ, m⟩), rfl⟩
  · congr 1; ext ⟨t, j⟩; by_cases e : j = i <;> simp [e, r]
  obtain ⟨c, e⟩ := c (fun y => if y.2 = i then k y.1 else 0)
    ⟨continuous_pi fun j => m.1.if_const (j = i) continuous_const, fun a b => funext fun j => by by_cases e : j = i <;> simp [Matrix.mulVec_diagonal, e, m.2.2]⟩
    (fun y n => if_neg n) (by rintro k' y ⟨t, j⟩ (rfl : j = i); exact z k' y t)
  replace e (t) : (c ᵥ* E.map r) (t, i) = k t := (congrFun e (t, i)).symm.trans (if_pos rfl)
  exact ⟨_, ⟨_, sum_mem fun (σ : τ) _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, σ.2, rfl⟩), rfl⟩,
    funext fun t => ((vec c i ((e _).trans m.2.1)).2 t).symm.trans (e t)⟩

theorem bounded (n : L.IsMap N) (s i) : ∃ (d : ℕ) (α : Fin d → S.X → S.V A →ₗ[A] A) (α₀ : Fin d → S.X → (S.H S.v → C) →ₗ[C] C),
    (∀ l, IsForm (S.Over W.ι) (fun x : Σ b : S.β, S.H b.1 => LinearMap.proj x.2 ∘ₗ LinearMap.proj x.1) (α l)) ∧
    ∀ᶠ χ in S.E.near C, χ ∈ S.gen → (∀ l (w : S.V A), IsJet.r (C := C) (α l χ w) = α₀ l χ (red C (w (S.v, i))) ∧
      ((∀ b, w b ∈ F.blocks.half s b χ) → α l χ (N.m χ w) = 0)) ∧
      ∀ k ∈ S.Z₀ (S.v, i) χ, (∀ l, α₀ l χ k = 0) → k ∈ bar C (F.blocks.half s (S.v, i) χ) := by
  classical
  obtain ⟨Γ, _, q, sep⟩ := exists_sep (S.K S.v) C ((Pow.norm_p p C).trans_lt (Pow.inv_p_lt p))
  obtain ⟨d, z, ov, hz⟩ := exists_over h W s
  let J := ν × cmType (S.K S.v) s ⊕ ν
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ((J → Fin d ⊕ ν) × (J → Γ × ν) × Γ)
  replace e := e.symm
  let M (l χ) := (rows (rU h (S.π S.v) χ) (z χ)).submatrix (e l).1 id
  obtain ⟨x, hx⟩ : ∃ x : S.H S.v × ν → (S.H S.v → C) →ₗ[C] C, ∀ y k, x y k = if y.2 = i then k y.1 else 0 :=
    ⟨fun y => if y.2 = i then .proj y.1 else 0, fun y k => by dsimp only; split_ifs <;> rfl⟩
  refine ⟨m, _, fun l χ => cramerLinearForm x ((M l χ).map (IsJet.r (C := C))) (Prod.map (weilToGalois <| q ·) id ∘ (e l).2.1) (weilToGalois (q (e l).2.2), i), fun l =>
    isForm_cramerLinearForm (J := Σ b : S.β, S.H b.1) (E := M l) (g := Prod.map (weilToGalois <| q ·) id ∘ (e l).2.1) (y := (weilToGalois (q (e l).2.2), i)) _
      (fun y => ⟨(S.v, y.2), y.1⟩) (overconvergentFunctions S W) (fun _ _ => ov _ _ _) fun _ => ov _ _ _, ?_⟩
  filter_upwards [hz, span_mu h F n] with χ ⟨coc, span⟩ ⟨B, hB, sp⟩ g
  obtain ⟨a, b, c⟩ := equations h n g sep B coc (span.trans (sp g s).symm) i
  have half (j) : F.blocks.half s (S.v, j) χ = (Submodule.span A (B j '' cmType (S.K S.v) s)).map (CrystallineBlocks.rep (S.v, j) χ) := by rw [CrystallineBlocks.half_eq F g.1, hB]
  simp only [cramerLinearForm_apply, hx]
  refine ⟨fun l w => ⟨b _ _ _ _, fun m => congrFun (a _ _ w (fun b => F.blocks.half_le _ _ _ (m b)) fun j => (half j).le (m _)) _⟩, fun k m z => ?_⟩
  rw [half]
  exact c k m fun k y t => by simpa only [M, e.apply_symm_apply] using z (e.symm (k, y, t))

end ArtinSoluble.L.Crys.CrystallineNaturality
