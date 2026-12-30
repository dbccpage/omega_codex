import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.SubalgebraShapes
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.GoodLocus
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Function IsLocalRing
variable {p n k : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {R Λ Λ' κ κ' J J' G : Type} [CommRing R] [CommRing Λ] [CommRing Λ'] [Field κ] [Field κ']
  [Algebra Λ κ] [Algebra Λ' κ'] [Fintype J] [Fintype J'] {d : Exp J n} {d' : Exp J' k}

theorem exists_denom (f : R →+* κ) {y : G → Mat n R} (h : Submodule.span κ (.range fun g => (y g).map f) = ⊤) :
    ∃ u, f u ≠ 0 ∧ ∀ m : Mat n R, u • m ∈ Submodule.span R (.range y) := by
  obtain ⟨ι, a, -, e, li⟩ := exists_linearIndependent' κ fun g => (y g).map f
  obtain ⟨a, li⟩ : ∃ a : Fin (n + 1) × Fin (n + 1) → G, LinearIndependent κ fun i => (y (a i)).map f :=
    ⟨_, li.comp _ ((Matrix.stdBasis κ _ _).indexEquiv (.mk li (e.trans h).ge)).injective⟩
  let M : Matrix _ (Fin (n + 1) × Fin (n + 1)) R := .of fun i j => y (a i) j.1 j.2
  refine ⟨M.det, fun z => ?_, fun m => ?_⟩
  · obtain ⟨c, c0, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 ((f.map_det M).symm.trans z)
    exact c0 (funext (Fintype.linearIndependent_iff.1 li c (Matrix.ext fun i j => (Matrix.sum_apply ..).trans (congrFun e (i, j)))))
  obtain ⟨c, e⟩ : ∃ c, M.vecMul c = M.det • fun j : _ × _ => m j.1 j.2 :=
    ⟨M.adjugate.vecMul fun j => m j.1 j.2, by rw [Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one]⟩
  rw [← show ∑ i, c i • y (a i) = M.det • m from Matrix.ext fun i j => (Matrix.sum_apply ..).trans (congrFun e (i, j))]
  exact Submodule.sum_smul_mem _ _ fun i _ => Submodule.subset_span ⟨_, rfl⟩

def mapL (f : R →+* κ) : Mat n R →ₛₗ[f] Mat n κ := ⟨⟨(·.map f), Matrix.map_add _ f.map_add⟩, fun _ _ => Matrix.ext fun _ _ => f.map_mul _ _⟩

theorem span_mapL (f : R →+* κ) : Submodule.span κ (.range (mapL (n := n) f)) = ⊤ :=
  (Submodule.eq_top_iff_forall_basis_mem (Matrix.stdBasis κ _ _)).2 fun ⟨i, j⟩ => Submodule.subset_span ⟨.single i j 1, by simp [mapL, Matrix.stdBasis_eq_single]⟩

theorem spansAt_iff (f : R →+* κ) {𝔭 : Ideal R} (e : ∀ a, f a = 0 ↔ a ∈ 𝔭) (y : G → Mat n R) :
    SpansAt y ⊤ 𝔭 ↔ Submodule.span κ (.range fun g => (y g).map f) = ⊤ := by
  refine ⟨fun ⟨u, u0, h⟩ => ?_, fun h => let ⟨u, a, b⟩ := exists_denom f h; ⟨u, mt (e u).2 a, fun m _ => Submodule.mem_sup_left (b m)⟩⟩
  have : Submodule.span R (.range y) ⊔ 𝔭 • ⊤ ≤ (Submodule.span κ (.range fun g => (y g).map f)).comap (mapL f) :=
    sup_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun g => Submodule.mem_comap.2 (Submodule.subset_span ⟨g, rfl⟩)))
      (Submodule.smul_le.2 fun a m x _ => by rw [Submodule.mem_comap, map_smulₛₗ, (e a).2 m, zero_smul]; exact zero_mem _)
  rw [eq_top_iff, ← span_mapL f, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  have := this (h m trivial)
  rwa [Submodule.mem_comap, map_smulₛₗ, Submodule.smul_mem_iff _ (mt (e u).1 u0)] at this

variable [IsCNL Λ] [IsCNL Λ'] {H : Subgroup (𝔾 p)} {P : Pl D J n κ} (hp : (p : Λ) ∈ maximalIdeal Λ)
include hp

theorem free_descend (φ : Λ →+* Λ') [IsLocalHom φ] (ι : κ →+* κ') (c : ∀ a, ι (algebraMap _ _ a) = algebraMap _ _ (φ a))
    (fr : (P.map ι).Free d H Λ' S .univ) : P.Free d H Λ S .univ := by
  intro y hy loc
  obtain ⟨ψ⟩ := padicHom_nonempty hp
  have eε (g : ↥(H ⊓ D.E.E)) : (epsChar _ Λ' κ' g : κ') = ι (epsChar _ Λ κ g) := by
    rw [epsChar_eq hp ψ, epsChar_eq (by simpa using map_nonunit φ _ hp) (φ.comp ψ), c]; rfl
  have co (g : ↥(H ⊓ D.E.E)) (z : Mat n κ' → κ') (m : Mat n κ) :
      (P.map ι).coadjointTateDual d H Λ' g z (mapL ι m) = ι (epsChar _ Λ κ g) * z (mapL ι (P.mul d (P.r g.1⁻¹) (P.mul d m (P.r g)))) := by
    rw [Pl.coadjointTateDual, eε]
    refine congrArg (_ * z ·) (.symm ((map_scaledMul ι).trans ?_))
    rw [Pl.mul, map_scaledMul]; rfl
  obtain ⟨Φ, eΦ⟩ : ∃ Φ : (Mat n κ →ₗ[κ] κ) → Mat n κ' →ₗ[κ'] κ', ∀ z m, Φ z m = ∑ i, ∑ j, ι (z (.single i j 1)) * m i j :=
    ⟨fun z => ∑ i, ∑ j, ι (z (.single i j 1)) • Matrix.entryLinearMap κ' κ' i j, by simp⟩
  have Φι (z : Mat n κ →ₗ[κ] κ) (m : Mat n κ) : Φ z (mapL ι m) = ι (z m) := by
    conv_rhs => rw [m.matrix_eq_sum_single]
    simp only [eΦ, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (ι.map_mul _ (m i j)).symm.trans ?_
    rw [mul_comm, ← smul_eq_mul, ← z.map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have ext (g : ↥(H ⊓ D.E.E)) (z : Mat n κ →ₗ[κ] κ) (w : Mat n κ' →ₗ[κ'] κ') (e : ∀ m, w (mapL ι m) = ι (P.coadjointTateDual d H Λ g z m)) (m : Mat n κ') :
      (P.map ι).coadjointTateDual d H Λ' g (Φ z) m = w m := by
    obtain ⟨L, eL⟩ : ∃ L : Mat n κ' →ₗ[κ'] κ', ∀ m, (P.map ι).coadjointTateDual d H Λ' g (Φ z) m = L m :=
      ⟨(epsChar _ Λ' κ' g : κ') • Φ z ∘ₗ Smo.cj d (P.map ι) g.1⁻¹, fun m => by rw [LinearMap.smul_apply, LinearMap.comp_apply, Smo.conjugationEnd_apply, inv_inv]; rfl⟩
    rw [eL, LinearMap.ext_on_range (span_mapL ι) (f := L) (g := w) fun m => by rw [← eL, co, e, Φι, ← ι.map_mul]; rfl]
  have ct {u : ↥(H ⊓ D.E.E) → κ} (h : IsCont Λ u) : IsCont Λ' fun g => ι (u g) := by
    let _ := φ.toAlgebra
    let _ := ((algebraMap Λ' κ').comp φ).toAlgebra
    have : IsScalarTower Λ Λ' κ' := .of_algebraMap_eq' rfl
    exact (h.map (AlgHom.toLinearMap (R := Λ) ⟨ι, c⟩)).extend (IsCont.jacobson_le φ)
  obtain ⟨z, hz⟩ := fr (fun g => Φ (y g)) (fun m _ => ⟨by simp only [eΦ]; exact .sum _ fun i _ => .sum _ fun j _ => (ct (hy _ trivial).1).mul (.const _),
      fun g h => by rw [ext g (y h) (Φ (y (g * h)) - Φ (y g)) fun m => by simp [Φι, (hy m trivial).2.1]]; simp,
      fun g i => by simp [eΦ, (hy _ trivial).2.2 g i]⟩) fun w a b =>
    let ⟨z, e⟩ := loc w a b; ⟨Φ z, fun m _ g i => by rw [ext g z (Φ (y g) + Φ z) fun m => by simp [Φι, e m trivial g i]]; simp⟩
  obtain ⟨r, r1, rm⟩ : ∃ r : κ' →+ κ, (∀ a, r (ι a) = a) ∧ ∀ a x, r (ι a * x) = a * r x := by
    let _ := ι.toAlgebra
    obtain ⟨r, e⟩ := (Algebra.linearMap κ κ').exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 ι.injective)
    exact ⟨r.toAddMonoidHom, LinearMap.congr_fun e, r.map_smul⟩
  refine ⟨⟨⟨fun m => r (z (mapL ι m)), by simp⟩, fun a m => by simp [map_smulₛₗ, rm]⟩, fun m _ g => ?_⟩
  have := congrArg r (hz (mapL ι m) trivial g)
  rwa [Φι, r1, r.map_sub, co, rm] at this

theorem free_quot (ch : (p : κ) ≠ 0) {Q : Pl D J' k κ} (F : Mat n κ →ₗ[κ] Mat k κ) (o : Surjective F) (mul : ∀ x y, F (P.mul d x y) = Q.mul d' (F x) (F y))
    (Fr : ∀ g, F (P.r g) = Q.r g) (ok : d.Ok) (inv : ∀ g ∈ D.K.G, P.mul d (P.r g) (P.r g⁻¹) = 1) (sp : Submodule.span κ (.range fun g : D.Γ => P.r g) = ⊤)
    (fr : P.Free d D.K.G Λ S .univ) : Q.Free d' D.K.G Λ S .univ := by
  intro y hy loc
  obtain ⟨ψ⟩ := padicHom_nonempty hp
  have co (g : ↥(D.K.G ⊓ D.E.E)) (z : Mat k κ →ₗ[κ] κ) (m : Mat n κ) : P.coadjointTateDual d D.K.G Λ g (z ∘ₗ F) m = Q.coadjointTateDual d' D.K.G Λ g z (F m) := by
    simp only [Pl.coadjointTateDual, LinearMap.comp_apply, mul, Fr]
  obtain ⟨z, hz⟩ := fr (fun g => y g ∘ₗ F) (fun m _ => by simpa only [co, LinearMap.comp_apply] using hy (F m) trivial) fun w a b =>
    let ⟨z, e⟩ := loc w a b; ⟨z ∘ₗ F, fun m _ => by simpa only [co, LinearMap.comp_apply] using e (F m) trivial⟩
  suffices key : ∀ m, F m = 0 → z m = 0 by
    obtain ⟨s, e⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 o)
    obtain ⟨w, rfl⟩ : ∃ w : Mat k κ →ₗ[κ] κ, w ∘ₗ F = z := ⟨z ∘ₗ s, LinearMap.ext fun m => sub_eq_zero.1 ((z.map_sub _ _).symm.trans
      (key (s (F m) - m) (by rw [F.map_sub, sub_eq_zero]; exact LinearMap.congr_fun e _)))⟩
    exact ⟨w, o.forall.2 fun m _ g => by simpa only [co, LinearMap.comp_apply] using hz m trivial g⟩
  have eq (g : 𝔾 p) (h : g ∈ D.K.G) (m : Mat n κ) (e : F m = 0) : algebraMap Λ κ (ψ (eps p g)) * z (P.mul d m (P.r g)) = z (P.mul d (P.r g) m) := by
    have := hz (P.mul d (P.r g) m) trivial ⟨g, h, D.K.le h⟩
    rw [LinearMap.comp_apply, show F _ = 0 by rw [mul, e]; simp [Pl.mul], map_zero, Pl.coadjointTateDual, epsChar_eq hp ψ] at this
    simpa only [Pl.mul, ← ok.assoc, ok.comm (inv g h), ok.one_mul] using sub_eq_zero.1 this.symm
  have tr (a m : Mat n κ) (e : F m = 0) : z (P.mul d m a) = z (P.mul d a m) := by
    have h := sp.ge (Submodule.mem_top (x := a))
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨g, rfl⟩ := h; simpa [show eps p g.1 = 1 from g.2.2] using eq g (D.Γ_le_K g.2) m e
    | zero => simp [Pl.mul]
    | add _ _ _ _ a b => simp only [Pl.mul] at a b; simp only [Pl.mul, dmul_add_left, dmul_add_right, map_add, a, b]
    | smul _ _ _ a => simp only [Pl.mul] at a; simp only [Pl.mul, dmul_smul_left, dmul_smul_right, map_smul, a]
  obtain ⟨g, ne⟩ : ∃ g : D.K.G, eps p g.1 ≠ 1 := by
    obtain ⟨c, -, su, -, z, -⟩ := D.K.exists_cyc
    exact (su 1).imp fun g a e => one_ne_zero (a.symm.trans ((z g).2 e))
  have ne : algebraMap Λ κ (ψ ((eps p g.1).1 - 1)) ≠ 0 := by
    rw [PadicInt.unitCoeff_spec (sub_ne_zero.2 (mt Units.val_eq_one.1 ne))]
    simp only [map_mul, map_pow, map_natCast]
    exact mul_ne_zero (((Units.isUnit _).map ψ).map _).ne_zero (pow_ne_zero _ ch)
  intro m e
  have e : F (P.mul d m (P.r g.1⁻¹)) = 0 := by rw [mul, e]; simp [Pl.mul]
  have := (eq g g.2 _ e).trans (tr _ _ e).symm
  simp only [Pl.mul, ok.assoc, ok.comm (inv g g.2), ok.mul_one] at this
  exact (mul_eq_zero_iff_left ne).1 (by simp [sub_mul, this])

end ArtinAllFields.EF.LocalAtP.TripodSolutions.GoodLocus
