import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.GaloisForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.TwistedIdealMembership
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.FittingIdeals.KuriharaNumbers
noncomputable section
namespace ArtinSoluble.L.Fix
open Lines Polynomial IsLocalRing
variable {p : ℕ} [Fact p.Prime] {Λ Λ' R : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ']
  [CommRing R]

open Matrix in
theorem simple_of_line {ν : Type} [Fintype ν] [DecidableEq ν] {φ : Matrix ν ν R} {ℓ} (h : IsLineMat 1 φ ℓ 0 0) :
    IsUnit (φ.charpolyRev.derivative.eval 1) := by
  obtain ⟨e, e1, e2⟩ := h.exists_fixed
  have u := h.isUnit e1
  have a : φ * vecMulVec e ℓ = vecMulVec e ℓ := by rw [mul_vecMulVec, e2]
  have b : vecMulVec e ℓ * φ = vecMulVec e ℓ := by simp [vecMulVec_mul, h.vecMul_φ]
  have c : vecMulVec e ℓ * vecMulVec e ℓ = vecMulVec e ℓ := by simp [vecMulVec_mul_vecMulVec, e1]
  have d : (vecMulVec e ℓ).charpolyRev = 1 - X := by
    rw [vecMulVec_eq Unit, Amitsur.charpolyRev_mul_comm, charpolyRev, det_unique]
    simp [-Matrix.map_mul, e1]
  generalize vecMulVec e ℓ = P at *
  have k : φ.charpolyRev = (1 - X) * (φ - P).charpolyRev := by
    have z : P.map C * (φ - P).map C = 0 := by rw [← Matrix.map_mul, mul_sub, b, c]; simp
    rw [← d, charpolyRev, charpolyRev, charpolyRev, ← det_mul]
    simp only [mul_sub, sub_mul, mul_one, one_mul, smul_mul_smul_comm, z]
    simp [Matrix.map_sub, smul_sub]
  have : (1 - (φ - P)) * (P + P - 1) = φ - 1 + (1 + 0 : R) • P := by simp [mul_sub, mul_add, sub_mul, a, c]; abel
  rw [← this, isUnit_iff_isUnit_det, det_mul] at u
  simpa [k, Amitsur.eval_charpolyRev] using isUnit_of_mul_isUnit_left u

theorem KolyvaginClassOrigin.map {B : Base p} {D : ArtinSoluble.R.Setting p} [B.Over D.K.toSubgroup] {Θ : ∀ S : Lev D.K, 𝔸 B Λ' S} {H H₁ ρ γ} (h : KolyvaginClassOrigin D Θ H ρ γ)
    (b : Λ' →+* Λ) [IsLocalHom b] (e : ∀ w ∉ D.pR, (H w).map b = H₁ w) :
    KolyvaginClassOrigin D (fun S => push B S S le_rfl subset_rfl b (Θ S)) H₁ (ρ.map b) γ := by
  intro S hS A R _ _ _ _ _ j _ x hj ⟨a, wide, un⟩ r hr irr ℓ hℓ n Q new hQ xγ
  obtain ⟨j', _, hj'⟩ := push_iwasawa (B := B) (T := S) (S := S) le_rfl subset_rfl b
  have χ : chi (x.comp (push B S S le_rfl subset_rfl b)) = chi x := MonoidHom.ext fun g => Units.ext (congrArg x (push_univ _ _ _ g))
  obtain ⟨κ, hκ, first⟩ := h S hS A R (j.comp j') (x.comp (push B S S le_rfl subset_rfl b)) (fun a => (congrArg x (hj' a)).trans (hj _))
    ⟨a, wide, fun g hg P h => by rw [RingHom.comp_apply, push_at]; exact un g hg _ (by simp [h])⟩ r
    (by rw [← hr, Det.map_map]; exact congrArg ρ.map (RingHom.ext fun a => congrArg x (push_algebraMap _ _ _ a))) irr ℓ hℓ n Q new (χ ▸ hQ) (χ ▸ xγ)
  refine ⟨κ, χ ▸ hκ, fun i T le hT m hu => ?_⟩
  obtain ⟨s, u, v, c, h0, h1, h2⟩ := first i T le hT m fun w hw φ hφ => by
    rw [RingHom.comp_apply, push_at, e w fun h => hw.2 (.inl (Set.union_subset hS.pPlaces_subset hS.R_subset h))]; exact hu w hw φ hφ
  have k (y) : lower B le (push B T T le_rfl subset_rfl b y) = push B S S le_rfl subset_rfl b (lower B le y) := by
    rw [lower, lower, push_push, push_push]; rfl
  refine ⟨push B T T le_rfl subset_rfl b s, _, _, c, ?_, (congrArg x (k u)).trans h1, (congrArg x (k v)).trans h2⟩
  simpa only [map_mul, map_add, map_sub, map_one, push_univ] using congrArg (push B T T le_rfl subset_rfl b) h0

variable {D : Setting p} {θ : Rep.Sys D Λ} {ρ : Det D.GK (ZMod p) Λ} {γ : D.GK}

theorem isFirst_of_isKur {S : Lev D.K} {x : 𝔸 D.B Λ S →+* R} {q : Marked p} {d : Finset Unit → R} (hb : θ.b = false)
    (h : θ.IsKurihara₂ x (fun _ => q) d) {c f : R} (hc : IsUnit c) (h0 : d ∅ = c * x (θ.Θ S)) (h1 : d {()} = c * f) :
    IsFirst D.toR θ.Θ θ.H x q f := fun T le hT m hu => by
  obtain ⟨s, a, hs, e, k⟩ := h T le hT fun _ => m
  rw [show primes D.K (fun _ : Unit => q) = q.w.prime D.K from Set.iUnion_const _] at k
  have u : IsUnit (x (θ.eul S (T.S \ (S.S ∪ q.w.prime D.K)))) :=
    finprod_mem_induction (s := {v : MulAction.orbitRel.Quotient D.K.toSubgroup (Place p) | v.out ∈ T.S \ (S.S ∪ q.w.prime D.K)}) (fun y => IsUnit (x y))
      (by simp) (fun _ _ a b => by rw [map_mul]; exact a.mul b) fun v hv => by
        have hφ := Classical.epsilon_spec (Place.exists_isFrob D.K v.out)
        simpa [hb, ArtinSoluble.R.Setting.branch] using hu _ hv (inK D.K (Classical.epsilon (v.out.IsFrob D.K))) (by rwa [inK, dif_pos hφ.1])
  refine ⟨s, a {()}, a ∅, ((hs.mul u).mul hc).unit, ?_, (k _).trans (by simp only [h1, IsUnit.unit_spec, mul_assoc]),
    (k _).trans (by simp only [h0, IsUnit.unit_spec, mul_assoc])⟩
  rw [e, Expansion.form, show (Finset.univ : Finset (Finset Unit)) = {{()}, ∅} by decide, Finset.sum_pair (by decide)]
  simp [Expansion.mono, Finset.card_compl]

theorem tie_of_isPivot (h : θ.KuriharaIdentity ρ) (hb : θ.b = false) (hρ : Rep.IsDet ρ θ.H)
    (lev : ∀ g x : D.GK, (x : 𝔾 p) ∈ ramKer D.K D.pR → ρ.poly (g * x) = ρ.poly g) (hγ : IsPivot D.B D.toR ρ γ) :
    KolyvaginClassOrigin D.toR θ.Θ θ.H ρ γ := by
  intro S hS A R _ _ _ _ _ j _ x hj ⟨a, wide, un⟩ r hr irr ℓ hℓ n Q new hQ xγ
  let _ := j.toAlgebra
  let _ := (j.comp (algebraMap Λ _)).toAlgebra
  let _ := (x.comp (algebraMap Λ _)).toAlgebra
  let _ := (x.comp (algebraMap (Iwasawa Λ (Torus D.K.toSubgroup S.S)) _)).toAlgebra
  have : IsScalarTower (Iwasawa Λ (Torus D.K.toSubgroup S.S)) A R := .of_algebraMap_eq hj
  have : IsScalarTower Λ A R := .of_algebraMap_eq fun a => (congrArg x (IsScalarTower.algebraMap_apply _ _ _ a)).trans (hj _)
  have : IsLocalHom (algebraMap Λ A) := RingHom.isLocalHom_comp j _
  have : IsLocalHom (algebraMap (Iwasawa Λ (Torus D.K.toSubgroup S.S)) A) := ‹IsLocalHom j›
  have xP (g P) : x (at' D.B S g P) = aeval (chi x g : R) P := (aeval_algHom_apply (AlgHom.mk (R := Λ) x fun _ => rfl) _ _).symm
  have poly (g) : (ρ.poly g).map (algebraMap Λ R) = (r g).charpolyRev := congrArg (·.poly g) hr
  have tr (g) : (r g).trace = -algebraMap Λ R ((ρ.poly g).coeff 1) := by rw [← coeff_map, poly]; simp
  have rep : r.IsRep Λ D.pR := ⟨PComplete.mem_maximalIdeal p Λ, irr.cont (by simpa only [tr] using ((hρ.cont 1).algebraMap R).neg),
    fun g hg => irr.ext fun k => by rw [mul_one, Matrix.trace_mul_comm, ← map_mul, tr, tr, hρ.unr g hg]⟩
  have sub : D.pR ⊆ S.S := Set.union_subset hS.pPlaces_subset hS.R_subset
  have lv : IsLevel D.K D.pR := (isLevel_pPlaces _).union (D.R_primeSet.mono D.K_le_F)
  have hW : (r.twist (chi x)).IsRep A S.S := ((rep.extend A).mono sub).twist ((chi_cont (D := D.toR) x fun _ => rfl).extend
    (by simp only [ringJacobson_eq_maximalIdeal]; exact fun a => map_nonunit j a))
    fun g ⟨w, a, b⟩ => chi_unr x a b
  have etw : Rep.tw x θ.b r = r.twist (chi x) := by rw [hb]; exact congrArg r.twist (one_mul _)
  have odd : p ≠ 2 := by have := D.seven_le; omega
  obtain ⟨v, hv, g₀, gI, ga⟩ := wide.ram
  have sound : Rep.Sound x γ θ.b A r ℓ := by
    refine ⟨hS, ⟨j, ‹_›, hj⟩, rep.extend A, etw ▸ ⟨odd, D.E.complex.mono D.K_le_E, S.level, ⟨v, hv.1, fun h => hv.2 (.inl h)⟩, hW.base _, ?_,
      fun w hw => ?_⟩, ⟨v, hv, g₀, gI, fun n hn => ?_⟩, xγ, hb ▸ rfl, hℓ⟩
    · have := irr.map (residue R)
      rw [Det.map_of] at this
      rw [eq_top_iff, ← this.span_eq_top, Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      exact (Submodule.smul_mem_iff _ ((chi x g).isUnit.map (residue R)).ne_zero).1 (Submodule.subset_span ⟨g, by ext; simp⟩)
    · obtain ⟨g, gD, ga⟩ := wide.dec w hw
      have k (c : Λ) : (1 - algebraMap Λ (ResidueField R) c • (r.twist (chi x)).base (ResidueField R) g).det ≠ 0 := by
        have := ((un g ga ((ρ.poly g).comp (C c * X)) (by simpa [coeff_zero_eq_eval_zero] using ρ.coeff_zero g)).map (residue R)).ne_zero
        rw [xP, aeval_comp, ← eval_map_algebraMap, poly, Amitsur.eval_charpolyRev, RingHom.map_det, map_sub, map_one, aeval_mul, aeval_C,
          aeval_X, mul_smul] at this
        exact this
      constructor <;> refine eq_bot_iff.2 fun y hy => ?_
      · refine Matrix.eq_zero_of_mulVec_eq_zero (k 1) ?_
        rw [map_one, one_smul, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
        exact (hy g gD).symm
      · refine Matrix.eq_zero_of_vecMul_eq_zero (k (epsChar D.K.toSubgroup Λ Λ g⁻¹)) ?_
        have := hy g⁻¹ (inv_mem gD)
        rw [MatRep.lin_apply, MatRep.tate_apply, inv_inv, epsChar_extend rep.p_mem, ← map_epsChar (Algebra.ofId Λ _), ← Matrix.transpose_smul,
          Matrix.mulVec_transpose] at this
        rw [Matrix.vecMul_sub, Matrix.vecMul_one, sub_eq_zero]
        exact this.symm
    · have := (un g₀ ga (1 - X ^ n) (by simp [hn.ne])).neg
      rwa [xP, aeval_sub, aeval_one, aeval_X_pow, neg_sub] at this
  have mem (i) : ((γ⁻¹ * inK D.K (Q i).φ : D.GK) : 𝔾 p) ∈ ramKer D.K D.pR := by simpa [coe_φ (new.deep i)] using (hQ i).2.1
  have cl (i) : toCl _ (pPlaces p) γ = toCl _ _ (inK D.K (Q i).φ) := by
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← cl_coe, ← Cl.map_cl le_rfl lv.pPlaces_subset (Subtype.prop _),
      cl_eq_one_of_mem_ramKer (mem i), map_one]
  have good (i) : D.Good (Q i).w := ⟨fun h => new.not_mem i (sub (.inl h)), (inK D.K.toSubgroup (Q i).φ).1, Bundle.φ_smul (new.deep i), Subtype.prop _,
    fun h => hγ.good.2 ((congrArg (D.classGroupToMinusQuotient _) (cl i)).trans h)⟩
  have ell (i) : D.B.ell (inK D.K.toSubgroup (Q i).φ).1 = 0 := by
    have : Fact _ := ⟨isLevel_pPlaces D.K.toSubgroup⟩
    have := congrArg (D.B.ellOn (toCl D.K.toSubgroup (pPlaces p))) (cl i)
    rw [Base.HasEll.ellOn_apply, Base.HasEll.ellOn_apply] at this
    exact this.symm.trans hγ.ell
  have eH (i) : θ.H (Q i).w = ρ.poly γ := by
    rw [← lev γ _ (mem i), mul_inv_cancel_left, hρ.frob _ (fun h => new.not_mem i (sub (.inr h))) (good i) (new.deep i).deep _
      ((coe_φ (new.deep i)).symm ▸ (new.deep i).isFrob) (ell i)]
  have er (i) : r (inK D.K (Q i).φ) = r γ := by rw [← mul_inv_cancel_left γ (inK _ _), map_mul, rep.ramKer lv.stable (mem i), mul_one]
  obtain ⟨d, hd, sp, -⟩ := h γ hγ S A R x r ℓ hr sound _ Q (fun _ => ℓ)
    { toIsNew := new, unr := fun i => (hQ i).1, good, ell := fun i => coe_φ (new.deep i) ▸ ell i, root := fun i => eH i ▸ hγ.root,
      branch := fun _ => hb ▸ rfl, through := fun i => (hQ i).2.2, line := fun i => er i ▸ hℓ }
  have th {κ : Type} (e : κ ↪ Fin n) : θ.Through x (Q ∘ e) := ⟨⟨fun _ => new.deep _, fun _ => new.not_mem _,
    fun _ _ g hg h => e.injective (new.inj _ _ g hg h)⟩, hS, fun _ => good _, fun i => (eH (e i)).symm ▸ hγ.root, fun _ => hb ▸ rfl, fun _ => (hQ _).2.2⟩
  have shrink {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ ↪ Fin n) {d'} (h : θ.IsKurihara₂ x (Q ∘ e) d') : ∃ u, IsUnit u ∧ ∀ J, d (J.map e) = u * d' J :=
    ⟨_, IsUnit.prod_iff.2 fun i _ => by
      have := simple_of_line hℓ
      rw [← poly, derivative_map, eval_one_map, ← eH i] at this
      rw [map_neg, map_neg]; exact this.neg, Rep.Sys.Through.shrink (Q := Q) (th (.refl _)) e hd h⟩
  obtain ⟨_, ⟨u, rfl⟩, h0⟩ := shrink (κ := Empty) .ofIsEmpty (Rep.Sys.isKur_empty hS)
  have h0 : d ∅ = _ := h0 ∅
  obtain ⟨κ, hκ, eκ⟩ := exists_isKolyvaginClasses_of_mem_span_forms (E := D.E) (ℓ := fun _ => ℓ) ⟨odd, .xi D.K_le_E S.level, hW, new, fun i => by simpa [(hQ i).2.2, er] using hℓ⟩
    (etw ▸ Submodule.smul_mem _ (↑u⁻¹ : R) sp)
  refine ⟨κ, by simpa [h0] using hκ, fun i => ?_⟩
  obtain ⟨d', hd'⟩ := (th (.punit i)).exists_isKur
  obtain ⟨_, ⟨c, rfl⟩, h1⟩ := shrink _ hd'
  refine isFirst_of_isKur hb hd' (c⁻¹ * u).isUnit ?_ ?_ <;> rw [Units.val_mul, mul_assoc, Units.eq_inv_mul_iff_mul_eq, ← h1]
  · exact h0
  · exact ((congrArg _ (eκ i)).trans (u.mul_inv_cancel_left _)).symm

end ArtinSoluble.L.Fix
