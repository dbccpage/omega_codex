import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiElement
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Basic
noncomputable section
namespace ArtinAllFields.EF.MC.DeterminantLimit
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Matrix
variable {p : ℕ} [Fact p.Prime] {ι σ Λ Λ' A A' : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  [CommRing Λ] [IsCNL Λ] [CommRing Λ'] [IsCNL Λ'] [CommRing A] [IsCNL A] [CommRing A'] [IsCNL A'] {f : Λ →+* A}

section
variable {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {t : Bool} {j : Blk.Unr p →+* Λ} {r r' : MatRep K.fixingSubgroup ι Λ}
  {c d : σ → Form K.fixingSubgroup ι A}

theorem pos_comp (k : IsPos t j f r c) (hp : p ≠ 2) (h : AtEdge f r) (h' : AtEdge f r') {X Y : Matrix ι ι Λ} (o : X * Y = 1)
    (e : ∀ g, r g * X = X * r' g) : IsPos t j f r' fun i => (c i).comp (X.map f) := by
  have e' (g) : Y * r g = r' g * Y := by
    have := congr(Y * ($(e g) * Y))
    rwa [mul_assoc, o, mul_one, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 o, one_mul] at this
  obtain ⟨z, u⟩ := k.indep
  refine ⟨⟨fun i v => ?_, fun l => ⟨fun g => Y *ᵥ (z l).1 g, fun g h => ?_, (z l).2.cont.map Y.mulVecLin, nofun⟩, ?_⟩, k.card, fun i => (k.form i).comp hp h h' e⟩
  · simpa only [Det.val_comp, mulVec_sub, mulVec_mulVec, ← Matrix.map_mul, e] using k.cycle i (X.map f *ᵥ v)
  · simp only [(z l).2.mul, mulVec_add, MatRep.lin_apply, mulVec_mulVec, e']
  · have (v : ι → Λ) : X.map f *ᵥ f ∘ (Y *ᵥ v) = f ∘ v := funext fun i => by rw [← f.map_mulVec, mulVec_mulVec, o, one_mulVec]; rfl
    simpa only [Form.on, Det.val_comp, this] using u

theorem exists_change (k : IsPos t j f r d) (hp : p ≠ 2) (φ : Λ →+* Λ') (_ : IsLocalHom φ) (a : A →+* A') (_ : IsLocalHom a) {f' : Λ' →+* A'}
    (q : ∀ x, a (f x) = f' (φ x)) {r' : MatRep K.fixingSubgroup ι Λ'} {j'} (h : AtEdge f' r') (k' : IsPos t j' f' r' fun i => (c i).map a)
    (er : r.map φ = r') (ej : φ.comp j = j') : IsCond f' r' (fun i => (d i).map a) ∧ ∃ (M : Matrix σ σ A') (b : Aˣ), M.det = a b ∧
      ∀ i, ((d i).map a).on f' r' = ∑ k, M i k • ((c k).map a).on f' r' := by
  subst er ej
  have km : IsPos t (φ.comp j) f' (r.map φ) fun i => (d i).map a :=
    ⟨CohomologyPosition.Fn.cond_map φ a (RingHom.ext q) k.1, k.card, fun i => CohomologyPosition.Fn.form_map φ a (RingHom.ext q) (k.form i)⟩
  choose M hM using fun i => (k'.isForm_iff hp h).1 (km.form i)
  obtain ⟨z, u, hu⟩ := k.indep
  have key : a.mapMatrix (of fun i l => (d i).on f r (z l)) = of M * a.mapMatrix (of fun i l => (c i).on f r (z l)) := by
    ext i l
    have := congrFun (hM i) ⟨fun g => φ ∘ (z l).1 g, fun g h => funext fun i => by
      rw [(z l).2.mul]; exact (φ.map_add _ _).trans (congrArg _ (φ.map_mulVec (r g) _ i)), .pi fun i => ((z l).2.cont.map (.proj i)).localHom φ, nofun⟩
    simpa [Form.on, Det.map_val, Function.comp_def, q, Matrix.mul_apply] using this
  apply_fun det at key
  rw [det_mul, ← a.map_det, ← a.map_det, ← hu] at key
  obtain ⟨v, hv⟩ := IsUnit.of_map a _ (isUnit_of_mul_isUnit_right ((congrArg IsUnit key).mp (u.isUnit.map a)))
  exact ⟨km.1, of M, u * v⁻¹, by rw [Units.val_mul, a.map_mul, key, ← hv, mul_assoc, ← a.map_mul, v.mul_inv, a.map_one, mul_one], hM⟩
end

theorem moduleValue_comp_eq_mulVec {G M : Type} [AddCommGroup M] [Module A M] (c : Form G ι A) (X : Matrix ι ι A) (z : G → ι → M) :
    Det.moduleFormValue (c.comp X) z = Det.moduleFormValue c fun g => mvec X (z g) := by
  change Finsupp.linearCombination A (Function.uncurry z) _ = _
  simp only [Form.comp, Finsupp.sum, map_sum, Finsupp.linearCombination_single, Det.moduleFormValue, mvec, Finset.smul_sum, mul_smul, Function.uncurry]

variable {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {ρ : MatRep F.G ι Λ} {S : F.Lev} {Δ : (Idx B F ι → F.G × ι) → Λ} (k : IsGal ρ S Δ)
  (s : F.G → F.G) (n : B.PrimesAboveP F.K → F.G) (hn : ∀ (v : B.PrimesAboveP F.K) g, s (B.loc F.K v.emb g) = n v * B.loc F.K v.emb g * (n v)⁻¹) (c : Conds B F ι A)
include k hn

theorem app_conj (cyc : IsCycles (B := B) f ρ fun v i => (c v i).comp ((ρ (n v)).map f)) : C.Gal.app (fun g : Idx B F ι → F.G × ι => f (Δ fun i => (g i).map s id)) c.glue =
    C.Gal.app (f ∘ Δ) (Conds.glue (B := B) fun v i => (c v i).comp ((ρ (n v)).map f)) := by
  obtain ⟨z, hz, m, D, u, P, e⟩ := k
  have l : C.Gal.app (fun g : Idx B F ι → F.G × ι => f (Δ fun i => (g i).map s id)) c.glue = (fromRows (D.map f)
      (of fun (i : Idx B F ι) k => (c i.1 i.2).val fun g a => f (u (z, s (B.loc F.K i.1.emb g) • z) a k))).det := by
    refine (C.Gal.app_det (D := D.map f) (fun (g : F.G × ι) k => f (u (z, s g.1 • z) g.2 k)) (fun g => ?_) _).trans ?_
    · rw [e, f.map_det]; congr 1; ext (i | i) j <;> rfl
    · congr 2; ext i k
      simp only [of_apply, Conds.glue, Form.push, Finsupp.linearCombination_mapDomain]
      simp [Finsupp.linearCombination_apply, Finsupp.sum, Form.val]
  rw [l, Det.app_eq f e]
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra Λ A, f = algebraMap Λ A := ⟨f.toAlgebra, rfl⟩
  refine C.Gal.ArtinFormalism.det_congr fun M _ _ x h ⟨v, i⟩ => ?_
  let _ := Module.compHom M (algebraMap Λ A)
  have : IsScalarTower Λ A M := .of_algebraMap_smul fun _ _ => rfl
  rw [matVec_map_algebraMap] at h
  obtain ⟨b, (hb : IsSymbol ..), eb⟩ : ∃ b ∈ ρ.H1 Λ S.set (tames S) M, ∀ t, mvec (u t) x = b t := ⟨_, (P M).mapsTo h, fun _ => rfl⟩
  have st (g : F.G) : g • z ∈ tames S := (Det.defect B hz).stable g g.2 z hz
  have mul (g h : F.G) : b (z, (g * h) • z) = b (z, g • z) + mvec (ρ g) (b (z, h • z)) := by
    rw [← hb.add _ hz _ (st g) _ (st (g * h)), mul_smul, hb.equiv]; rfl
  have key (n g : F.G) : b (z, (n * g * n⁻¹) • z) + mvec (ρ n) (b (z, n⁻¹ • z)) = mvec (ρ n) (b (z, g • z)) + mvec (ρ (n * g)) (b (z, n⁻¹ • z)) := by
    have := mul n n⁻¹
    rw [mul_inv_cancel, one_smul, add_eq_left.1 (hb.add _ hz _ hz _ hz)] at this
    rw [mul, mul]; linear_combination (norm := abel) -this
  have zero (y : ι → M) : (Det.moduleFormValue (c v i) fun g => mvec ((ρ (n v * B.loc F.K v.emb g)).map (algebraMap Λ A)) y) =
      Det.moduleFormValue (c v i) fun _ => mvec ((ρ (n v)).map (algebraMap Λ A)) y := by
    rw [Det.mval_mvec_eq_sum_smul, Det.mval_mvec_eq_sum_smul]
    have sub {y y'} (h : (c v i).val (y - y') = 0) : (c v i).val y = (c v i).val y' := sub_eq_zero.1 (((Det.formValueLinear (c v i)).map_sub y y').symm.trans h)
    refine Finset.sum_congr rfl fun k _ => congrArg (fun a : A => a • y k) (sub ?_)
    have := cyc v i (Pi.single k 1)
    simp only [Det.val_comp, mulVec_sub, mulVec_mulVec, ← Matrix.map_mul] at this
    simp only [mulVec_single_one] at this
    simp only [ρ.map_mul]; exact this
  refine (Det.mval_mvec_eq_sum_smul (c v i) (fun g => (u (z, s (B.loc F.K v.emb g) • z)).map (algebraMap Λ A)) x).symm.trans ?_
  simp only [Det.mulVec_rows_eq_moduleFormValue, moduleValue_comp_eq_mulVec, matVec_map_algebraMap, eb, hn] at zero ⊢
  have add (y y' : _ → ι → M) : (Det.moduleFormValue (c v i) fun g => y g + y' g) = Det.moduleFormValue (c v i) y + Det.moduleFormValue (c v i) y' := by simp [Det.moduleFormValue]
  have := congrArg (Det.moduleFormValue (c v i)) (funext fun g => key (n v) (B.loc F.K v.emb g))
  rwa [add, add, zero, add_left_inj] at this

theorem xi_conj [PComplete p Λ] (h : ρ.IsRep Λ S.set) (ne : (tames S).Nonempty) (reg : IsReg B f ρ) {c₀ : Conds B F ι A} (cyc₀ : IsCycles f ρ c₀)
    (w : B.PrimesAboveP F.K → Λˣ) (X : B.PrimesAboveP F.K → Matrix ι ι A) (hX : ∀ v, (ρ (n v)).map f = f (w v) • X v) (cyc : IsCycles (B := B) f ρ fun v i => (c v i).comp (X v))
    (M : ∀ v : B.PrimesAboveP F.K, Matrix (Half v × ι) (Half v × ι) A) (e : ∀ v i, ((c v i).comp (X v)).on f (cpt ρ v) = ∑ k, M v i k • (c₀ v k).on f (cpt ρ v)) :
    ∃ u : Λˣ, C.Gal.app (fun g : Idx B F ι → F.G × ι => f (Δ fun i => (g i).map s id)) c.glue = f u * ((∏ v, (M v).det) * xi f ρ S c₀) := by
  have val (v i z) : ((c v i).comp ((ρ (n v)).map f)).val z = f (w v) * ((c v i).comp (X v)).val z := by
    simp only [Det.val_comp, hX, smul_mulVec]; exact (Det.formValueLinear (c v i)).map_smul (f (w v)) fun g => X v *ᵥ z g
  have cy : IsCycles (B := B) f ρ fun v i => (c v i).comp ((ρ (n v)).map f) := fun v i y => (val ..).trans (mul_eq_zero_of_right _ (cyc v i y))
  obtain ⟨u, hu⟩ := k.eq_xi h ne
  refine ⟨u * ∏ v, w v ^ Fintype.card (Half v × ι), ?_⟩
  rw [app_conj k s n hn c cy, hu A f _ cy, xi_change h ne reg (c := c₀) (fun v => f (w v) • M v) fun v i => ?_]
  · simp [Finset.prod_mul_distrib, mul_assoc]
  · simp only [Matrix.smul_apply, smul_assoc, ← Finset.smul_sum, ← e]; exact funext fun _ => val ..

end ArtinAllFields.EF.MC.DeterminantLimit
